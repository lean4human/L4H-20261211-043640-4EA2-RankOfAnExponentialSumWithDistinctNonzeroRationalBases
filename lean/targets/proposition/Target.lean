import Mathlib

-- Source (note.tex, Section 1, following RSB Section 2): s : ℕ → ℤ satisfies a recurrence
-- of order d if, for all sufficiently large n, s(n+d) = c_{d-1}s(n+d-1)+⋯+c_0 s(n) with
-- c_i ∈ ℚ and c_0 ≠ 0; for d = 0 the recurrence says s is eventually zero
-- ("an eventually zero sequence has rank zero").
def HasRatRecOfOrder (s : ℕ → ℤ) (d : ℕ) : Prop :=
  ∃ c : ℕ → ℚ, (d = 0 ∨ c 0 ≠ 0) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (s (n + d) : ℚ) = ∑ i ∈ Finset.range d, c i * (s (n + i) : ℚ)

-- Source: rank s is the least such order d.
noncomputable def seqRank (s : ℕ → ℤ) : ℕ := sInf {d : ℕ | HasRatRecOfOrder s d}

-- Source Lemma 2: t(n) = Σ a_i v_i^n integer-valued, v_i distinct nonzero rationals,
-- a_i nonzero rationals ⇒ rank t = h; and every recurrence with complex coefficients
-- (same shape as the rank definition) valid for large n has order ≥ h.
def wishpool_target_prop : Prop :=
  ∀ (h : ℕ) (v a : Fin h → ℚ) (t : ℕ → ℤ),
    Function.Injective v → (∀ i, v i ≠ 0) → (∀ i, a i ≠ 0) →
    (∀ n : ℕ, (t n : ℚ) = ∑ i, a i * v i ^ n) →
    seqRank t = h ∧
    ∀ (d : ℕ) (c : ℕ → ℂ), (d = 0 ∨ c 0 ≠ 0) →
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (t (n + d) : ℂ) = ∑ i ∈ Finset.range d, c i * (t (n + i) : ℂ)) →
      h ≤ d
