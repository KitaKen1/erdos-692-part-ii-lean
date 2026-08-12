# Erdős Problem 692, Part II: existence of a maximum

This repository gives a complete Lean proof of the target theorem for
[Erdős Problem 692, Part II](https://www.erdosproblems.com/692), as registered in
Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/692.lean).

For every fixed natural number `n`, let `δ₁(n,m)` be the natural density of the integers
having exactly one divisor in the open interval `(n,m)`. The proof shows that `δ₁(n,m)`
attains a maximum as `m` ranges over the integers greater than `n + 1`.

**Try it in Lean4Web:** [open the standalone proof](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Ferdos-692-part-ii-lean%2Frefs%2Fheads%2Fmain%2Flean4web%2FErdos692PartIILean4Web.lean)

## Main result

The Formal Conjectures target leaves the answer as a placeholder. This formalization
supplies the explicit noncomputable choice `maximizingIndex n`:

```lean
theorem erdos_692.parts.ii (n : ℕ) :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      IsGreatest (δ n '' Set.Ioi (n + 1)) (δ n (maximizingIndex n)) := by
  ...
```

Here `maximizingIndex n` is chosen from an explicit finite interval. Thus the result
proves that a maximizing endpoint exists; it does not claim a simple closed formula for
the first or unique maximizing endpoint.

## Mathematical explanation (AI-generated)

The predicate “`x` has exactly one divisor in `(n,m)`” is periodic with period `m!`.
This gives the canonical density

```text
δ₁(n,m) = #{x < m! : x has exactly one divisor in (n,m)} / m!.
```

At the first admissible endpoint,

```text
δ₁(n,n+2) = 1/(n+1),
```

because the only possible divisor is `n+1`.

For sufficiently large `m`, the interval `(n,m)` contains two disjoint finite blocks of
primes `P` and `Q`, each with a sufficiently large reciprocal sum. If an integer has
exactly one divisor in `(n,m)`, it cannot be divisible by both a prime from `P` and a
prime from `Q`; hence it avoids every prime in `P`, or it avoids every prime in `Q`.
The density of integers avoiding a finite prime set `P` is

```text
∏ p ∈ P, (1 - 1/p),
```

and the proof bounds this product using the reciprocal-prime sum. The two avoidance
densities together are strictly smaller than `1/(n+1)`. Therefore every sufficiently
large endpoint has density below `δ₁(n,n+2)`, so a global maximum is attained in the
remaining finite interval.

The only number-theoretic growth input is Mathlib's theorem that supplies a finite block
of primes with reciprocal sum at least `1/2`.

## Files

| Path | Lean | Purpose |
| --- | --- | --- |
| `lean/Erdos692PartII.lean` | 4.27.0 | Standalone Mathlib proof matching the Formal Conjectures-era toolchain. |
| `lean4web/Erdos692PartIILean4Web.lean` | 4.34.0-rc1 | Single-file version for the current Lean4Web environment. |

Both files contain the complete argument. There are no custom axioms, `sorry`, or
`admit` placeholders.

## Local verification

Lean 4.27.0 version:

```bash
cd lean
lake update
lake exe cache get
lake build
```

Lean4Web / Lean 4.34.0-rc1 version:

```bash
cd lean4web
lake update
lake exe cache get
lake build
```

Each file ends with `#print axioms Erdos692.erdos_692.parts.ii`. The expected output
contains only Lean/Mathlib's standard logical foundations:

```text
[propext, Classical.choice, Quot.sound]
```

## References

- [Erdős Problem 692](https://www.erdosproblems.com/692)
- [Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/692.lean)
- P. Erdős, “Some unconventional problems in number theory,” *Astérisque* (1979), 73–82.

## AI usage disclosure

This formalization was assisted by ChatGPT 5.6 sol and Codex GPT 5.6 sol with xhigh reasoning.
