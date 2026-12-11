import Target

open Polynomial

private theorem exponential_annihilator {K : Type} [Field K] {h : ℕ}
    (v a : Fin h → K) (t : ℕ → K)
    (ht : ∀ n, t n = ∑ i, a i * v i ^ n)
    (d : ℕ) (c : ℕ → K) (P : K[X])
    (hP : ∀ x, P.eval x = x ^ d - ∑ j ∈ Finset.range d, c j * x ^ j) (n : ℕ) :
    ∑ i, a i * v i ^ n * P.eval (v i) =
      t (n + d) - ∑ j ∈ Finset.range d, c j * t (n + j) := by
  simp only [hP, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ht, pow_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem exponential_lower {K : Type} [Field K] {h : ℕ}
    (v a : Fin h → K) (t : ℕ → K) (hv : Function.Injective v)
    (hv0 : ∀ i, v i ≠ 0) (ha0 : ∀ i, a i ≠ 0)
    (ht : ∀ n, t n = ∑ i, a i * v i ^ n)
    (d : ℕ) (c : ℕ → K) (N : ℕ)
    (hrec : ∀ n, N ≤ n → t (n + d) = ∑ j ∈ Finset.range d, c j * t (n + j)) :
    h ≤ d := by
  classical
  let Q : K[X] := X ^ d - ∑ j ∈ Finset.range d, C (c j) * X ^ j
  have hQ (x : K) : Q.eval x = x ^ d - ∑ j ∈ Finset.range d, c j * x ^ j := by
    simp [Q, Polynomial.eval_finsetSum]
  have hQdeg : Q.natDegree ≤ d := by
    apply (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) _)
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (Finset.mem_range.mp hi).le)
  have hQ0 : Q ≠ 0 := by
    have hsum : (∑ j ∈ Finset.range d, C (c j) * X ^ j).coeff d = 0 := by
      rw [Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ d := (Finset.mem_range.mp hi).ne
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    have hcoeff : Q.coeff d = 1 := by simp [Q, hsum]
    intro hz
    simp [hz] at hcoeff
  let w (i : Fin h) := a i * v i ^ N * Q.eval (v i)
  have hw (j : Fin h) : (∑ i, w i * v i ^ j.val) = 0 := by
    have he := exponential_annihilator v a t ht d c Q hQ (N + j.val)
    rw [hrec _ (Nat.le_add_right _ _), sub_self] at he
    rw [← he]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    rw [pow_add]
    ring
  have hw0 : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv hw
  have hroot (i : Fin h) : v i ∈ Q.roots := by
    apply (Polynomial.mem_roots hQ0).mpr
    have he : w i = 0 := congrFun hw0 i
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (ha0 i) (pow_ne_zero _ (hv0 i)))
  have hsubset : Finset.univ.image v ⊆ Q.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hroot i)
  calc
    h = (Finset.univ.image v).card := by simp [Finset.card_image_of_injective _ hv]
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsubset
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ d := hQdeg

private theorem exponential_upper {h : ℕ} (v a : Fin h → ℚ) (t : ℕ → ℤ)
    (hv0 : ∀ i, v i ≠ 0) (ht : ∀ n, (t n : ℚ) = ∑ i, a i * v i ^ n) :
    HasRatRecOfOrder t h := by
  classical
  let P : ℚ[X] := ∏ i, (X - C (v i))
  have hm : P.Monic := Polynomial.monic_prod_X_sub_C v Finset.univ
  have hd : P.natDegree = h := by
    rw [show P = ∏ i, (X - C (v i)) from rfl, Polynomial.natDegree_prod_of_monic]
    · simp
    · exact fun i _ => Polynomial.monic_X_sub_C (v i)
  let c (j : ℕ) := -P.coeff j
  have hc : c 0 ≠ 0 := by
    change -P.coeff 0 ≠ 0
    rw [neg_ne_zero, Polynomial.coeff_zero_eq_eval_zero]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, Finset.prod_ne_zero_iff, neg_ne_zero]
    exact fun i _ => hv0 i
  have hP (x : ℚ) : P.eval x = x ^ h - ∑ j ∈ Finset.range h, c j * x ^ j := by
    rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ]
    have hl : P.coeff h = 1 := hd ▸ hm.coeff_natDegree
    rw [hl, one_mul, add_comm]
    simp only [c, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hroot (i : Fin h) : P.eval (v i) = 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  refine ⟨c, Or.inr hc, 0, fun n _ => ?_⟩
  have he := exponential_annihilator v a (fun n => (t n : ℚ)) ht h c P hP n
  simp only [hroot, mul_zero, Finset.sum_const_zero] at he
  exact sub_eq_zero.mp he.symm

theorem wishpool_solution : wishpool_target_prop := by
  intro h v a t hv hv0 ha0 ht
  have hupper := exponential_upper v a t hv0 ht
  have hlower (d : ℕ) (hd : HasRatRecOfOrder t d) : h ≤ d := by
    obtain ⟨c, _, N, hrec⟩ := hd
    exact exponential_lower v a (fun n => (t n : ℚ)) hv hv0 ha0 ht d c N hrec
  constructor
  · change sInf {d : ℕ | HasRatRecOfOrder t d} = h
    exact le_antisymm (Nat.sInf_le hupper) (le_csInf ⟨h, hupper⟩ fun d hd => hlower d hd)
  · intro d c _ hrec
    obtain ⟨N, hrec⟩ := hrec
    let f : ℚ →+* ℂ := Rat.castHom ℂ
    have htc (n : ℕ) : (t n : ℂ) = ∑ i, f (a i) * (f (v i)) ^ n := by
      have hh : f (t n : ℚ) = (t n : ℂ) := by
        change ((t n : ℚ) : ℂ) = (t n : ℂ)
        exact Rat.cast_intCast (t n)
      rw [← hh, ht n, map_sum]
      simp only [map_mul, map_pow]
    exact exponential_lower (f ∘ v) (f ∘ a) (fun n => (t n : ℂ))
      (f.injective.comp hv) (fun i hi => hv0 i (f.injective (hi.trans (map_zero f).symm)))
      (fun i hi => ha0 i (f.injective (hi.trans (map_zero f).symm))) htc d c N hrec
