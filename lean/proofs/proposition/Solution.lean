import Target

open scoped BigOperators ComplexOrder MatrixOrder Matrix

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

private def projector : Qubit := Matrix.single 0 0 1

private def resetChannel : Qubit →ₗ[ℂ] Qubit :=
  (LinearMap.id.smulRight projector).comp (Matrix.traceLinearMap (Fin 2) ℂ ℂ)

private theorem reset_apply (X : Qubit) :
    resetChannel X = X.trace • projector := rfl

private theorem basis_entry (a b i j : Fin 2) :
    resetChannel (Matrix.single a b (1 : ℂ)) i j =
      if i = 0 ∧ j = 0 ∧ a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [reset_apply, projector, Matrix.trace]

private def kraus (n : ℕ) (a : Fin 2) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun i j => if i.1 = 0 ∧ j = (a, i.2) then 1 else 0

private theorem kraus_sandwich (n : ℕ) (a : Fin 2)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (i j : Fin 2 × Fin n) :
    (kraus n a * X * (kraus n a)ᴴ) i j =
      if i.1 = 0 ∧ j.1 = 0 then X (a, i.2) (a, j.2) else 0 := by
  have left (k : Fin 2 × Fin n) :
      (kraus n a * X) i k = if i.1 = 0 then X (a, i.2) k else 0 := by
    by_cases hi : i.1 = 0 <;> simp [Matrix.mul_apply, kraus, hi]
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus, left, hi, hj]

private theorem reset_completely_positive (n : ℕ)
    (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (hX : X.PosSemidef) :
    Matrix.PosSemidef (fun i j : Fin 2 × Fin n =>
      ∑ a : Fin 2, ∑ b : Fin 2,
        resetChannel (Matrix.single a b (1 : ℂ)) i.1 j.1 * X (a, i.2) (b, j.2)) := by
  have hk := (hX.mul_mul_conjTranspose_same (kraus n 0)).add
    (hX.mul_mul_conjTranspose_same (kraus n 1))
  have heq : (fun i j : Fin 2 × Fin n =>
      ∑ a : Fin 2, ∑ b : Fin 2,
        resetChannel (Matrix.single a b (1 : ℂ)) i.1 j.1 * X (a, i.2) (b, j.2)) =
      kraus n 0 * X * (kraus n 0)ᴴ + kraus n 1 * X * (kraus n 1)ᴴ := by
    ext i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;>
      simp [basis_entry, Fin.sum_univ_two, Matrix.add_apply, kraus_sandwich, hi, hj]
  rw [heq]
  exact hk

private theorem commutator_trace_nonpos {A B : Qubit}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace ((A * B - B * A) ^ 2)).re ≤ 0 := by
  let D := A * B - B * A
  have hD : Dᴴ = -D := by
    simp [D, Matrix.conjTranspose_mul, hA.eq, hB.eq, neg_sub]
  have h := (Matrix.posSemidef_conjTranspose_mul_self D).trace_nonneg
  have hreal : 0 ≤ (Matrix.trace (Dᴴ * D)).re := (Complex.nonneg_iff.mp h).1
  rw [hD, neg_mul, Matrix.trace_neg, Complex.neg_re] at hreal
  simpa [D, pow_two] using hreal

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  refine ⟨resetChannel, reset_completely_positive, ?_, ?_, ?_⟩
  · intro X
    simp [reset_apply, projector]
  · intro h
    have h' := congrArg (fun X : Qubit => X 1 1) h
    simp [reset_apply, projector] at h'
  · rintro m w ρ ⟨hw, _, hρ⟩
    have reset_state (i : Fin m) : resetChannel (ρ i) = projector := by
      rw [reset_apply, (hρ i).2, one_smul]
    simp only [reset_state, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Matrix.trace_zero, Complex.zero_re, mul_zero, Finset.sum_const_zero, neg_zero]
    apply neg_nonneg.mpr
    exact Finset.sum_nonpos fun i _ =>
      Finset.sum_nonpos fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i) (hw j))
          (commutator_trace_nonpos (hρ i).1.isHermitian (hρ j).1.isHermitian)
