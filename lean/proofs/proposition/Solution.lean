import Target
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem unitWalkZero :
    NormedSpace.exp ((Real.pi / 2) • (Complex.I • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))) 0 0 = 0 := by
  -- Diagonalize the two-vertex adjacency matrix.
  let p : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
  let q : Matrix (Fin 2) (Fin 2) ℂ := !![1/2, 1/2; 1/2, -1/2]
  let t : ℂ := (↑(Real.pi / 2) : ℂ) * Complex.I
  let e : Fin 2 → ℂ := ![t, -t]
  have hpq : p * q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [p, q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hu : IsUnit p := IsUnit.of_mul_eq_one q hpq
  have hq : p⁻¹ = q := Matrix.inv_eq_right_inv hpq
  have hdiag : (Real.pi / 2) • (Complex.I • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) =
      p * diagonal e * q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [p, q, e, t, Complex.real_smul] <;>
      ring
  have hexp : NormedSpace.exp (p * diagonal e * q) =
      p * diagonal (fun i => Complex.exp (e i)) * q := by
    have he : NormedSpace.exp e = fun i => Complex.exp (e i) := by
      funext i
      rw [Complex.exp_eq_exp_ℂ]
      change (Pi.evalRingHom (fun _ : Fin 2 => ℂ) i) (NormedSpace.exp e) = _
      exact NormedSpace.map_exp _ (continuous_apply i) e
    rw [← hq, Matrix.exp_conj p (diagonal e) hu, Matrix.exp_diagonal, he]
  rw [hdiag, hexp]
  have hcos : Complex.cos (↑(Real.pi / 2) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hsum : Complex.exp t + Complex.exp (-t) = 0 := by
    dsimp [t]
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hcos]
    ring
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp [p, q, e, ← add_mul, hsum]

-- The single-vertex factor contributes a unique second coordinate.
private abbrev factorOrder : Fin 2 → ℕ := Fin.cases 2 (fun _ => 1)
private abbrev Vertex := (i : Fin 2) → Fin (factorOrder i)

private theorem second_eq (a b : Fin 1) : a = b := Subsingleton.elim a b

private def vertexEquiv : Vertex ≃ Fin 2 where
  toFun v := v 0
  invFun i := Fin.cases (motive := fun j => Fin (factorOrder j)) i (fun _ => (0 : Fin 1))
  left_inv v := by
    funext j
    fin_cases j
    · rfl
    · exact second_eq _ _
  right_inv _ := rfl

private theorem cartesianEntry (x y : Vertex) :
    (if ∃ i : Fin 2, x i ≠ y i ∧ ∀ j : Fin 2, j ≠ i → x j = y j
      then 1 else 0 : ℂ) = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        (vertexEquiv x) (vertexEquiv y) := by
  have h : (∃ i : Fin 2, x i ≠ y i ∧ ∀ j : Fin 2, j ≠ i → x j = y j) ↔
      vertexEquiv x ≠ vertexEquiv y := by
    constructor
    · rintro ⟨i, hi, _⟩
      fin_cases i
      · exact hi
      · exact (hi (second_eq _ _)).elim
    · intro hi
      refine ⟨0, hi, ?_⟩
      intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact second_eq _ _
  rw [if_congr h rfl rfl]
  generalize vertexEquiv x = i
  generalize vertexEquiv y = j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem cartesianWalkZero :
    let A : Matrix Vertex Vertex ℂ := fun x y =>
      if ∃ i : Fin 2, x i ≠ y i ∧ ∀ j : Fin 2, j ≠ i → x j = y j then 1 else 0
    NormedSpace.exp ((Real.pi / 2) • (Complex.I • A)) (vertexEquiv.symm 0)
      (vertexEquiv.symm 0) = 0 := by
  intro A
  let e := Matrix.reindexAlgEquiv ℂ ℂ vertexEquiv.symm
  have hA : e (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = A := by
    ext x y
    exact (cartesianEntry x y).symm
  have hcont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hs (M : Matrix (Fin 2) (Fin 2) ℂ) :
      e ((Real.pi / 2) • (Complex.I • M)) =
        (Real.pi / 2) • (Complex.I • e M) := by
    ext i j
    rfl
  have hmap (M : Matrix (Fin 2) (Fin 2) ℂ) :
      e (NormedSpace.exp M) = NormedSpace.exp (e M) := by
    let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.map_exp e.toRingHom hcont M
  rw [← hA, ← hs, ← hmap]
  change NormedSpace.exp ((Real.pi / 2) •
    (Complex.I • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)))
      (vertexEquiv (vertexEquiv.symm 0)) (vertexEquiv (vertexEquiv.symm 0)) = 0
  simpa only [Equiv.apply_symm_apply] using unitWalkZero

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  have hpos (i : Fin 2) : 0 < factorOrder i := by
    fin_cases i <;> decide
  have hprod := h 2 factorOrder (by decide) hpos
  dsimp only at hprod
  have hdirect : (fun x y : Vertex => if ∀ i : Fin 2, x i ≠ y i then 1 else 0 :
      Matrix Vertex Vertex ℂ) = 0 := by
    ext x y
    have hn : ¬ ∀ i : Fin 2, x i ≠ y i := fun h => h 1 (second_eq _ _)
    change (if ∀ i : Fin 2, x i ≠ y i then 1 else 0 : ℂ) = 0
    rw [ite_eq_right hn]
  have hcart := hprod.mpr (by
    rw [hdirect]
    intro u
    refine ⟨1, one_pos, fun t _ => ?_⟩
    change (1 : ℝ) ≤ ‖(NormedSpace.exp
      (t • (Complex.I • (0 : Matrix Vertex Vertex ℂ))) : Matrix Vertex Vertex ℂ) u u‖
    simp)
  obtain ⟨C, hC, hbound⟩ := hcart (vertexEquiv.symm 0)
  have hz := hbound (Real.pi / 2) (by positivity)
  rw [cartesianWalkZero, norm_zero] at hz
  exact (not_le_of_gt hC) hz
