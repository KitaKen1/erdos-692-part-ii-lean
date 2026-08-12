import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

#eval Lean.versionString

/-!
# Erdős Problem 692, Part II: existence of a maximizing endpoint

This standalone Mathlib proof supplies an answer to the target theorem registered in
Formal Conjectures. For every fixed `n`, the density of integers having exactly one divisor
in `(n, m)` attains a maximum as `m` ranges over the integers greater than `n + 1`.

No custom axioms, `sorry`, or `admit` are used.
-/

open Filter
open scoped Topology

namespace Set

noncomputable abbrev partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  (S ∩ Set.Iio b).ncard / (Set.Iio b).ncard

def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun b ↦ S.partialDensity b) atTop (𝓝 α)

end Set

namespace Erdos692

def exactlyOneDivisorIn (n m : ℕ) : Set ℕ :=
  {x | {d ∈ Set.Ioo n m | d ∣ x}.ncard = 1}

def IsDelta₁ (n m : ℕ) (δ : ℝ) : Prop :=
  (exactlyOneDivisorIn n m).HasDensity δ

lemma ncard_setOf_inter_Iio_eq_count (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ({x | p x} ∩ Set.Iio b).ncard = Nat.count p b := by
  classical
  rw [Nat.count_eq_card_filter_range]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

lemma count_shift_eq_of_periodic (p : ℕ → Prop) [DecidablePred p] {a : ℕ}
    (hp : Function.Periodic p a) (x : ℕ) :
    Nat.count (fun k ↦ p (x + k)) a = Nat.count p a := by
  have h := Nat.filter_Ico_card_eq_of_periodic x a p hp
  have hmap : (Finset.Ico 0 a).map (addLeftEmbedding x) = Finset.Ico x (x + a) := by
    simpa using Finset.map_add_left_Ico 0 a x
  rw [← hmap] at h
  simpa [Nat.count_eq_card_filter_range, Finset.filter_map, Nat.Ico_zero_eq_range] using h

lemma count_add_period (p : ℕ → Prop) [DecidablePred p] {a : ℕ}
    (hp : Function.Periodic p a) (x : ℕ) :
    Nat.count p (x + a) = Nat.count p x + Nat.count p a := by
  rw [Nat.count_add, count_shift_eq_of_periodic p hp x]

lemma count_add_mul_period (p : ℕ → Prop) [DecidablePred p] {a : ℕ}
    (hp : Function.Periodic p a) (r q : ℕ) :
    Nat.count p (r + q * a) = Nat.count p r + q * Nat.count p a := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← add_assoc, count_add_period p hp, ih, Nat.succ_mul]
      exact Nat.add_assoc _ _ _

theorem hasDensity_of_periodic (p : ℕ → Prop) [DecidablePred p] {a : ℕ}
    (ha : 0 < a) (hp : Function.Periodic p a) :
    {x | p x}.HasDensity ((Nat.count p a : ℝ) / a) := by
  have hcount (b : ℕ) :
      Nat.count p b = Nat.count p (b % a) + (b / a) * Nat.count p a := by
    conv_lhs => rw [← Nat.mod_add_div b a]
    rw [mul_comm a (b / a)]
    exact count_add_mul_period p hp (b % a) (b / a)
  have hquot : Tendsto (fun b : ℕ ↦ ((b / a : ℕ) : ℝ) / b) atTop
      (𝓝 (1 / (a : ℝ))) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (a : ℝ)) (by positivity)).comp
      tendsto_natCast_atTop_atTop
    convert h using 1
    funext b
    simp only [Function.comp_apply]
    rw [show (1 / (a : ℝ)) * b = (b : ℝ) / a by
      simp [div_eq_mul_inv, mul_comm], Nat.floor_div_eq_div]
  have hrem : Tendsto (fun b : ℕ ↦ (Nat.count p (b % a) : ℝ) / b) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ))
    · filter_upwards [eventually_gt_atTop 0] with b hb
      positivity
    · filter_upwards [eventually_gt_atTop 0] with b hb
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.count_le p).trans (Nat.mod_lt b ha).le
  rw [Set.HasDensity]
  convert hrem.add (hquot.const_mul (Nat.count p a : ℝ)) using 1
  · funext b
    rw [Set.partialDensity, ncard_setOf_inter_Iio_eq_count, hcount,
      Nat.cast_add, Nat.cast_mul]
    have hIio : (Set.Iio b).ncard = b := by
      have hset : Set.Iio b = (Finset.range b : Set ℕ) := by
        ext x
        simp
      rw [hset, Set.ncard_coe_finset, Finset.card_range]
    rw [hIio]
    ring
  · ring

lemma exactlyOneDivisorIn_periodic (n m : ℕ) :
    Function.Periodic (fun x ↦ x ∈ exactlyOneDivisorIn n m) m.factorial := by
  intro x
  change ({d ∈ Set.Ioo n m | d ∣ x + m.factorial}.ncard = 1) =
    ({d ∈ Set.Ioo n m | d ∣ x}.ncard = 1)
  apply congrArg (· = 1)
  apply congrArg Set.ncard
  ext d
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hd, hdiv⟩
    have hfact : d ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact ⟨hd, (Nat.dvd_add_iff_left hfact).mpr hdiv⟩
  · rintro ⟨hd, hdiv⟩
    have hfact : d ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact ⟨hd, (Nat.dvd_add_iff_left hfact).mp hdiv⟩

noncomputable def canonicalDelta₁ (n m : ℕ) : ℝ :=
  ((exactlyOneDivisorIn n m ∩ Set.Iio m.factorial).ncard : ℝ) / m.factorial

lemma canonicalDelta₁_spec (n m : ℕ) : IsDelta₁ n m (canonicalDelta₁ n m) := by
  classical
  convert hasDensity_of_periodic (fun x ↦ x ∈ exactlyOneDivisorIn n m) (Nat.factorial_pos m)
    (exactlyOneDivisorIn_periodic n m) using 1
  rw [canonicalDelta₁]
  congr 1
  exact_mod_cast
    (ncard_setOf_inter_Iio_eq_count
      (fun x ↦ x ∈ exactlyOneDivisorIn n m) m.factorial)

lemma isDelta₁_unique {n m : ℕ} {a b : ℝ} (ha : IsDelta₁ n m a) (hb : IsDelta₁ n m b) :
    a = b := by
  letI : (atTop : Filter ℕ).NeBot := inferInstance
  have ha' : Tendsto (fun k : ℕ ↦ (exactlyOneDivisorIn n m).partialDensity k) atTop (𝓝 a) :=
    ha
  have hb' : Tendsto (fun k : ℕ ↦ (exactlyOneDivisorIn n m).partialDensity k) atTop (𝓝 b) :=
    hb
  exact tendsto_nhds_unique ha' hb'

lemma exactlyOneDivisorIn_succ_succ (n : ℕ) :
    exactlyOneDivisorIn n (n + 2) = {x | n + 1 ∣ x} := by
  have hIoo : Set.Ioo n (n + 2) = {n + 1} := by
    ext d
    simp only [Set.mem_Ioo, Set.mem_singleton_iff]
    omega
  ext x
  rw [exactlyOneDivisorIn, hIoo]
  change {d ∈ ({n + 1} : Set ℕ) | d ∣ x}.ncard = 1 ↔ n + 1 ∣ x
  by_cases h : n + 1 ∣ x
  · have hs : {d ∈ ({n + 1} : Set ℕ) | d ∣ x} = {n + 1} := by
      ext d
      constructor
      · rintro ⟨hd, -⟩
        exact hd
      · intro hd
        simp only [Set.mem_singleton_iff] at hd ⊢
        subst d
        exact ⟨rfl, h⟩
    rw [hs]
    simp [h]
  · have hs : {d ∈ ({n + 1} : Set ℕ) | d ∣ x} = ∅ := by
      ext d
      constructor
      · rintro ⟨hd, hdx⟩
        simp only [Set.mem_singleton_iff] at hd
        subst d
        exact (h hdx).elim
      · simp
    rw [hs]
    simp [h]

lemma count_dvd_period (k : ℕ) (hk : 0 < k) : Nat.count (fun x ↦ k ∣ x) k = 1 := by
  rw [Nat.count_eq_card_filter_range]
  have h : (Finset.range k).filter (fun x ↦ k ∣ x) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hdx⟩
      exact Nat.eq_zero_of_dvd_of_lt hdx hx
    · rintro rfl
      simp [hk]
  rw [h]
  simp

lemma multiples_hasDensity (k : ℕ) (hk : 0 < k) :
    {x : ℕ | k ∣ x}.HasDensity (1 / k) := by
  convert hasDensity_of_periodic (fun x ↦ k ∣ x) hk (fun x ↦ ?_) using 1
  · rw [count_dvd_period k hk]
    norm_num
  · exact propext (Nat.dvd_add_iff_left (dvd_refl k)).symm

lemma canonicalDelta₁_succ_succ (n : ℕ) : canonicalDelta₁ n (n + 2) = 1 / (n + 1) := by
  apply isDelta₁_unique (canonicalDelta₁_spec n (n + 2))
  rw [IsDelta₁, exactlyOneDivisorIn_succ_succ]
  simpa only [Nat.cast_add, Nat.cast_one] using multiples_hasDensity (n + 1) (by omega)

def Avoids (P : Finset ℕ) : Set ℕ :=
  {x | ∀ p ∈ P, ¬p ∣ x}

lemma avoids_eq_coprime (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Avoids P = {x | (P.prod id).Coprime x} := by
  ext x
  simp only [Avoids, Set.mem_setOf_eq]
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hp
    exact (hP p hp).coprime_iff_not_dvd.mpr (h p hp)
  · intro h p hp
    exact (hP p hp).coprime_iff_not_dvd.mp (h p hp)

lemma prod_primes_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : 0 < P.prod id := by
  exact Finset.prod_pos fun p hp ↦ (hP p hp).pos

lemma avoids_hasDensity (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (Avoids P).HasDensity ((Nat.totient (P.prod id) : ℝ) / P.prod id) := by
  rw [avoids_eq_coprime P hP]
  convert hasDensity_of_periodic (fun x ↦ (P.prod id).Coprime x) (prod_primes_pos P hP)
    (Nat.periodic_coprime (P.prod id)) using 1
  rw [Nat.count_eq_card_filter_range]
  rfl

lemma totient_prod_primes_div (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (Nat.totient (P.prod id) : ℝ) / P.prod id = ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      have hprime := hP p (by simp)
      have hP' : ∀ q ∈ P, q.Prime := fun q hq ↦ hP q (by simp [hq])
      have hcop : p.Coprime (P.prod id) := hprime.coprime_iff_not_dvd.mpr <| by
        intro hd
        obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finset_prod_iff id).mp hd
        exact hp ((Nat.prime_dvd_prime_iff_eq hprime (hP' q hq)).mp hdq ▸ hq)
      simp only [id_eq] at hcop ⊢
      rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hprime,
        Finset.prod_insert hp]
      have ih' := ih hP'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      have hP0 : ((P.prod id : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (prod_primes_pos P hP').ne'
      calc
        (↑((p - 1) * (P.prod id).totient) : ℝ) / ↑(p * P.prod id) =
            ((p - 1 : ℕ) : ℝ) / p * (((P.prod id).totient : ℝ) / P.prod id) := by
          push_cast
          field_simp
        _ = ((p - 1 : ℕ) : ℝ) / p * (∏ q ∈ P, (1 - 1 / (q : ℝ))) := by rw [ih']
        _ = (1 - 1 / (p : ℝ)) * ∏ q ∈ P, (1 - 1 / (q : ℝ)) := by
          rw [Nat.cast_sub hprime.one_le]
          field_simp
          ring

lemma one_add_sum_le_prod_one_add {P : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ p ∈ P, 0 ≤ f p) :
    1 + ∑ p ∈ P, f p ≤ ∏ p ∈ P, (1 + f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      rw [Finset.sum_insert hp, Finset.prod_insert hp]
      have hfp := hf p (by simp)
      have hsum : 0 ≤ ∑ q ∈ P, f q := Finset.sum_nonneg fun q hq ↦ hf q (by simp [hq])
      calc
        1 + (f p + ∑ q ∈ P, f q) ≤ (1 + f p) * (1 + ∑ q ∈ P, f q) := by nlinarith
        _ ≤ (1 + f p) * ∏ q ∈ P, (1 + f q) := by
          gcongr
          exact ih fun q hq ↦ hf q (by simp [hq])

lemma prod_one_sub_one_div_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ (1 + ∑ p ∈ P, (1 / (p : ℝ)))⁻¹ := by
  have hminus_nonneg : ∀ p ∈ P, 0 ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hprime := hP p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    rw [sub_nonneg, div_le_one hp0]
    exact_mod_cast hprime.one_le
  have hfactor : ∀ p ∈ P, 1 - 1 / (p : ℝ) ≤ (1 + 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hprime := hP p hp
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 / (p : ℝ))]
  calc
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ))⁻¹ := by
      exact Finset.prod_le_prod (fun p hp ↦ hminus_nonneg p hp) (fun p hp ↦ hfactor p hp)
    _ = (∏ p ∈ P, (1 + 1 / (p : ℝ)))⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ (1 + ∑ p ∈ P, (1 / (p : ℝ)))⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      exact one_add_sum_le_prod_one_add fun p hp ↦ by positivity

def nextCut (k : ℕ) : ℕ :=
  (4 ^ (k.primesBelow.card + 1)).succ

def primeBlock (k : ℕ) : Finset ℕ :=
  (nextCut k).primesBelow \ k.primesBelow

lemma primeBlock_sum (k : ℕ) :
    1 / 2 ≤ ∑ p ∈ primeBlock k, (1 / (p : ℝ)) := by
  simpa [primeBlock, nextCut] using one_half_le_sum_primes_ge_one_div k

lemma primeBlock_nonempty (k : ℕ) : (primeBlock k).Nonempty := by
  by_contra h
  have hs := primeBlock_sum k
  rw [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  norm_num at hs

lemma primeBlock_mem_bounds {k p : ℕ} (hp : p ∈ primeBlock k) :
    k ≤ p ∧ p < nextCut k := by
  have hp' := Finset.mem_sdiff.mp hp
  refine ⟨?_, Nat.lt_of_mem_primesBelow hp'.1⟩
  have hprime := Nat.prime_of_mem_primesBelow hp'.1
  have hnot : ¬p < k := fun hlt ↦ hp'.2 (Nat.mem_primesBelow.mpr ⟨hlt, hprime⟩)
  omega

lemma lt_nextCut (k : ℕ) : k < nextCut k := by
  obtain ⟨p, hp⟩ := primeBlock_nonempty k
  exact (primeBlock_mem_bounds hp).1.trans_lt (primeBlock_mem_bounds hp).2

def blockEnd (k : ℕ) : ℕ → ℕ
  | 0 => k
  | r + 1 => blockEnd (nextCut k) r

def primeBlocks (k : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | r + 1 => primeBlock k ∪ primeBlocks (nextCut k) r

lemma le_blockEnd (k r : ℕ) : k ≤ blockEnd k r := by
  induction r generalizing k with
  | zero => simp [blockEnd]
  | succ r ih =>
      simp only [blockEnd]
      exact (lt_nextCut k).le.trans (ih (nextCut k))

lemma primeBlocks_mem_bounds {k r p : ℕ} (hp : p ∈ primeBlocks k r) :
    k ≤ p ∧ p < blockEnd k r := by
  induction r generalizing k with
  | zero => simp [primeBlocks] at hp
  | succ r ih =>
      simp only [primeBlocks, Finset.mem_union] at hp
      simp only [blockEnd]
      rcases hp with hp | hp
      · have h := primeBlock_mem_bounds hp
        exact ⟨h.1, h.2.trans_le (le_blockEnd (nextCut k) r)⟩
      · have h := ih hp
        exact ⟨(lt_nextCut k).le.trans h.1, h.2⟩

lemma primeBlocks_primes {k r p : ℕ} (hp : p ∈ primeBlocks k r) : p.Prime := by
  induction r generalizing k with
  | zero => simp [primeBlocks] at hp
  | succ r ih =>
      simp only [primeBlocks, Finset.mem_union] at hp
      rcases hp with hp | hp
      · exact Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1
      · exact ih hp

lemma primeBlock_disjoint_primeBlocks (k r : ℕ) :
    Disjoint (primeBlock k) (primeBlocks (nextCut k) r) := by
  rw [Finset.disjoint_left]
  intro p hp hps
  exact (not_lt_of_ge (primeBlocks_mem_bounds hps).1) (primeBlock_mem_bounds hp).2

lemma primeBlocks_sum (k r : ℕ) :
    (r : ℝ) / 2 ≤ ∑ p ∈ primeBlocks k r, (1 / (p : ℝ)) := by
  induction r generalizing k with
  | zero => simp [primeBlocks]
  | succ r ih =>
      rw [primeBlocks, Finset.sum_union (primeBlock_disjoint_primeBlocks k r)]
      have h₁ := primeBlock_sum k
      have h₂ := ih (nextCut k)
      push_cast
      linarith

lemma hasDensity_le_add_of_subset_union {S A B : Set ℕ} {δ α β : ℝ}
    (hS : S.HasDensity δ) (hA : A.HasDensity α) (hB : B.HasDensity β)
    (hsub : S ⊆ A ∪ B) : δ ≤ α + β := by
  rw [Set.HasDensity] at hS hA hB
  apply le_of_tendsto_of_tendsto hS (hA.add hB)
  filter_upwards [eventually_gt_atTop 0] with b hb
  rw [Set.partialDensity, Set.partialDensity, Set.partialDensity, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  calc
    (S ∩ Set.Iio b).ncard ≤ ((A ∩ Set.Iio b) ∪ (B ∩ Set.Iio b)).ncard := by
      apply Set.ncard_le_ncard _ ((Set.finite_Iio b).subset (by
        rintro x (hx | hx) <;> exact hx.2))
      rintro x ⟨hxS, hxb⟩
      rcases hsub hxS with hxA | hxB
      · exact Or.inl ⟨hxA, hxb⟩
      · exact Or.inr ⟨hxB, hxb⟩
    _ ≤ (A ∩ Set.Iio b).ncard + (B ∩ Set.Iio b).ncard := Set.ncard_union_le _ _

lemma exactlyOne_subset_avoids_union {n m : ℕ} {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, n < p ∧ p < m) (hQ : ∀ q ∈ Q, n < q ∧ q < m)
    (hPQ : Disjoint P Q) : exactlyOneDivisorIn n m ⊆ Avoids P ∪ Avoids Q := by
  intro x hx
  by_cases hxP : x ∈ Avoids P
  · exact Or.inl hxP
  right
  by_contra hxQ
  simp only [Avoids, Set.mem_setOf_eq, not_forall, Classical.not_not] at hxP hxQ
  obtain ⟨p, hpP, hpx⟩ := hxP
  obtain ⟨q, hqQ, hqx⟩ := hxQ
  have hpS : p ∈ {d ∈ Set.Ioo n m | d ∣ x} := ⟨hP p hpP, hpx⟩
  have hqS : q ∈ {d ∈ Set.Ioo n m | d ∣ x} := ⟨hQ q hqQ, hqx⟩
  have hfinite : {d ∈ Set.Ioo n m | d ∣ x}.Finite :=
    (Set.finite_Ioo n m).subset fun d hd ↦ hd.1
  have hpq : p = q := (Set.ncard_le_one_iff hfinite).mp (show
    {d ∈ Set.Ioo n m | d ∣ x}.ncard ≤ 1 by simpa [exactlyOneDivisorIn] using hx.le) hpS hqS
  subst q
  exact (Finset.disjoint_left.mp hPQ) hpP hqQ

lemma avoids_density_lt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) (hN : 0 < N)
    (hsum : 2 * (N : ℝ) ≤ ∑ p ∈ P, (1 / (p : ℝ))) :
    (Nat.totient (P.prod id) : ℝ) / P.prod id < 1 / (2 * (N : ℝ)) := by
  rw [totient_prod_primes_div P hP]
  calc
    ∏ p ∈ P, (1 - 1 / (p : ℝ))
        ≤ (1 + ∑ p ∈ P, (1 / (p : ℝ)))⁻¹ := prod_one_sub_one_div_le P hP
    _ ≤ (1 + 2 * (N : ℝ))⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      linarith
    _ < (2 * (N : ℝ))⁻¹ := by
      apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      linarith
    _ = 1 / (2 * (N : ℝ)) := by rw [one_div]

def blockCount (n : ℕ) : ℕ := 4 * (n + 1)

def middleCut (n : ℕ) : ℕ := blockEnd (n + 1) (blockCount n)

def searchBound (n : ℕ) : ℕ := blockEnd (middleCut n) (blockCount n)

def leftPrimes (n : ℕ) : Finset ℕ := primeBlocks (n + 1) (blockCount n)

def rightPrimes (n : ℕ) : Finset ℕ := primeBlocks (middleCut n) (blockCount n)

lemma lt_blockEnd_of_pos (k : ℕ) {r : ℕ} (hr : 0 < r) : k < blockEnd k r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [blockEnd]
  exact (lt_nextCut k).trans_le (le_blockEnd (nextCut k) r)

lemma succ_succ_lt_searchBound (n : ℕ) : n + 2 < searchBound n := by
  have hcount : 0 < blockCount n := by simp [blockCount]
  have h₁ : n + 1 < middleCut n := lt_blockEnd_of_pos (n + 1) hcount
  have h₂ : middleCut n < searchBound n := lt_blockEnd_of_pos (middleCut n) hcount
  omega

lemma leftPrimes_prime (n : ℕ) : ∀ p ∈ leftPrimes n, p.Prime := by
  intro p hp
  exact primeBlocks_primes hp

lemma rightPrimes_prime (n : ℕ) : ∀ p ∈ rightPrimes n, p.Prime := by
  intro p hp
  exact primeBlocks_primes hp

lemma leftPrimes_sum (n : ℕ) :
    (2 * (n + 1) : ℝ) ≤ ∑ p ∈ leftPrimes n, (1 / (p : ℝ)) := by
  have h := primeBlocks_sum (n + 1) (blockCount n)
  rw [leftPrimes]
  convert h using 1 <;> simp [blockCount] <;> ring

lemma rightPrimes_sum (n : ℕ) :
    (2 * (n + 1) : ℝ) ≤ ∑ p ∈ rightPrimes n, (1 / (p : ℝ)) := by
  have h := primeBlocks_sum (middleCut n) (blockCount n)
  rw [rightPrimes]
  convert h using 1 <;> simp [blockCount] <;> ring

lemma left_right_disjoint (n : ℕ) : Disjoint (leftPrimes n) (rightPrimes n) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact (not_lt_of_ge (primeBlocks_mem_bounds hq).1) (primeBlocks_mem_bounds hp).2

lemma canonicalDelta₁_tail_lt (n m : ℕ) (hm : searchBound n ≤ m) :
    canonicalDelta₁ n m < canonicalDelta₁ n (n + 2) := by
  have hPbounds : ∀ p ∈ leftPrimes n, n < p ∧ p < m := by
    intro p hp
    have h := primeBlocks_mem_bounds hp
    exact ⟨by omega, h.2.trans_le (le_blockEnd (middleCut n) (blockCount n) |>.trans hm)⟩
  have hQbounds : ∀ q ∈ rightPrimes n, n < q ∧ q < m := by
    intro q hq
    have h := primeBlocks_mem_bounds hq
    have hnmid : n + 1 ≤ middleCut n := le_blockEnd (n + 1) (blockCount n)
    exact ⟨by omega, h.2.trans_le hm⟩
  have hle := hasDensity_le_add_of_subset_union
    (canonicalDelta₁_spec n m)
    (avoids_hasDensity (leftPrimes n) (leftPrimes_prime n))
    (avoids_hasDensity (rightPrimes n) (rightPrimes_prime n))
    (exactlyOne_subset_avoids_union hPbounds hQbounds (left_right_disjoint n))
  have hPlt := avoids_density_lt (leftPrimes n) (leftPrimes_prime n) (n + 1) (by omega)
    (by simpa only [Nat.cast_add, Nat.cast_one] using leftPrimes_sum n)
  have hQlt := avoids_density_lt (rightPrimes n) (rightPrimes_prime n) (n + 1) (by omega)
    (by simpa only [Nat.cast_add, Nat.cast_one] using rightPrimes_sum n)
  rw [canonicalDelta₁_succ_succ]
  have hn : (0 : ℝ) < n + 1 := by positivity
  calc
    canonicalDelta₁ n m ≤
        (Nat.totient ((leftPrimes n).prod id) : ℝ) / (leftPrimes n).prod id +
          (Nat.totient ((rightPrimes n).prod id) : ℝ) / (rightPrimes n).prod id := hle
    _ < 1 / (2 * (n + 1) : ℝ) + 1 / (2 * (n + 1) : ℝ) := by
      apply add_lt_add
      · simpa only [Nat.cast_add, Nat.cast_one] using hPlt
      · simpa only [Nat.cast_add, Nat.cast_one] using hQlt
    _ = 1 / (n + 1 : ℝ) := by field_simp; ring

def candidateIndices (n : ℕ) : Finset ℕ :=
  Finset.Ico (n + 2) (searchBound n)

lemma candidateIndices_nonempty (n : ℕ) : (candidateIndices n).Nonempty := by
  refine ⟨n + 2, ?_⟩
  simp [candidateIndices, succ_succ_lt_searchBound]

lemma maximizer_exists (n : ℕ) :
    ∃ m ∈ candidateIndices n, ∀ j ∈ candidateIndices n,
      canonicalDelta₁ n j ≤ canonicalDelta₁ n m :=
  Finset.exists_max_image (candidateIndices n) (canonicalDelta₁ n) (candidateIndices_nonempty n)

noncomputable def maximizingIndex (n : ℕ) : ℕ :=
  Classical.choose (maximizer_exists n)

lemma maximizingIndex_mem (n : ℕ) : maximizingIndex n ∈ candidateIndices n :=
  (Classical.choose_spec (maximizer_exists n)).1

lemma canonicalDelta₁_le_maximizingIndex (n : ℕ) {m : ℕ} (hm : m ∈ candidateIndices n) :
    canonicalDelta₁ n m ≤ canonicalDelta₁ n (maximizingIndex n) :=
  (Classical.choose_spec (maximizer_exists n)).2 m hm

lemma canonicalDelta₁_isGreatest (n : ℕ) :
    IsGreatest (canonicalDelta₁ n '' Set.Ioi (n + 1))
      (canonicalDelta₁ n (maximizingIndex n)) := by
  constructor
  · refine ⟨maximizingIndex n, ?_, rfl⟩
    have hm := maximizingIndex_mem n
    simp [candidateIndices] at hm ⊢
    omega
  · rintro y ⟨m, hm, rfl⟩
    by_cases hmb : m < searchBound n
    · apply canonicalDelta₁_le_maximizingIndex n
      simp only [candidateIndices, Finset.mem_Ico]
      constructor
      · simpa only [Set.mem_Ioi] using hm
      · exact hmb
    · have htail := canonicalDelta₁_tail_lt n m (le_of_not_gt hmb)
      have hbase : n + 2 ∈ candidateIndices n := by
        simp [candidateIndices, succ_succ_lt_searchBound]
      exact htail.le.trans (canonicalDelta₁_le_maximizingIndex n hbase)

/--
The exact Formal Conjectures target after choosing `maximizingIndex n` as its answer.
-/
theorem erdos_692.parts.ii (n : ℕ) :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      IsGreatest (δ n '' Set.Ioi (n + 1)) (δ n (maximizingIndex n)) := by
  intro δ hδ
  have hfun : δ n = canonicalDelta₁ n := by
    funext m
    exact isDelta₁_unique (hδ n m) (canonicalDelta₁_spec n m)
  rw [hfun]
  exact canonicalDelta₁_isGreatest n

end Erdos692

#check Erdos692.erdos_692.parts.ii
#print axioms Erdos692.erdos_692.parts.ii
