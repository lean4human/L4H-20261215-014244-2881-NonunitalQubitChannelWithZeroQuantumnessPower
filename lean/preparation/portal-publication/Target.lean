import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder in
def wishpool_target_prop : Prop :=
  let QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
  let isDensity := fun (X : QubitMatrix) =>
    Matrix.PosSemidef X ∧ Matrix.trace X = 1
  let quantumness := fun (m : ℕ) (weights : Fin m → ℝ) (states : Fin m → QubitMatrix) =>
    -(∑ i : Fin m, ∑ j : Fin m,
      (weights i * weights j) *
        (Matrix.trace ((states i * states j - states j * states i) ^ 2)).re)
  let completelyPositive := fun (channel : QubitMatrix →ₗ[ℂ] QubitMatrix) =>
    ∀ (n : ℕ) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ), X.PosSemidef →
      Matrix.PosSemidef (fun i j : Fin 2 × Fin n =>
        ∑ a : Fin 2, ∑ b : Fin 2,
          channel (Matrix.single a b (1 : ℂ)) i.1 j.1 * X (a, i.2) (b, j.2))
  ∃ channel : QubitMatrix →ₗ[ℂ] QubitMatrix,
    completelyPositive channel ∧
    (∀ X : QubitMatrix, Matrix.trace (channel X) = Matrix.trace X) ∧
    channel (1 : QubitMatrix) ≠ 1 ∧
    ∀ (m : ℕ) (weights : Fin m → ℝ) (states : Fin m → QubitMatrix),
      ((∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧ (∀ i, isDensity (states i))) →
        quantumness m weights (fun i => channel (states i)) ≤ quantumness m weights states
