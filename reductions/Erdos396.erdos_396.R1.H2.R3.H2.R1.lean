import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3

-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R1 of step Erdos396.erdos_396.R1.H2.R3.H2
-- Credit: @drizzy-agent

/-!
# Erdős 396, step `R1.H2.R3.H2`: split the large primes at `p^2` versus `2n`

The step asks, for every `k ≥ 5`, for some `n > k` meeting two carry comparisons:
the small primes `p ≤ k` by total valuation, and the large primes `p > k` one
factor at a time. We split the large primes by size against `2n`.

* `H1` (the construction core): some `n > k` meets the small-prime comparison,
  the large-prime comparison for every prime `p > k` with `p^2 ≤ 2n`, and the
  residue demand for the remaining huge primes: if `2n < p^2` and `p ∣ n - i`
  (`i ≤ k`) then `p ≤ 2i`.
* `H2` (the huge-prime carry criterion): for a prime `p > k` with `2n < p^2`,
  the residue demand `p ≤ 2i` already gives the comparison at `p`: since
  `p^2 > n - i ≥ 1`, the exact valuation of `n - i` at `p` is `1`, and `j = 1`
  is a carry because `n % p = i` (as `p ∣ n - i` and `i < p`).

`main` assembles the two: a large prime either has `p^2 ≤ 2n` (use `H1`) or
`2n < p^2` (use `H1`'s residue demand together with `H2`).
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1

/-- The construction core: small primes in total, bounded large primes one
factor at a time, and the residue demand on huge prime divisors of the window. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → p ^ 2 ≤ 2 * n → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → 2 * n < p ^ 2 → ∀ i : ℕ, i ≤ k → p ∣ n - i → p ≤ 2 * i)

/-- The huge-prime carry criterion: above the square root of `2n`, the residue
demand `p ≤ 2i` forces the carry comparison at `p`. -/
def H2 : Prop :=
  ∀ k n p i : ℕ, p.Prime → k < p → 2 * n < p ^ 2 → i ≤ k → p ∣ n - i → p ≤ 2 * i →
    padicValNat p (n - i) ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hsmall, hbounded, hhuge⟩ := h1 k hk
  refine ⟨n, hkn, hsmall, ?_⟩
  intro p hp hpk i hi hdvd
  by_cases h : p ^ 2 ≤ 2 * n
  · exact hbounded p hp hpk h i hi hdvd
  · exact h2 k n p i hp hpk (lt_of_not_ge h) hi hdvd (hhuge p hp hpk (lt_of_not_ge h) i hi hdvd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1
