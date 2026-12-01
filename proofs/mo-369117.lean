import OMAStatements.S_mo_369117

open Matrix

private def U (c : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, c; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  have hmul : ∀ a b : ℝ, (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, b; 0, 1] =
      !![1, a + b; 0, 1] := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hz : ∀ (c : ℝ) (m : ℤ),
      ((U c ^ m : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, m * c; 0, 1] := by
    intro c m
    induction m with
    | zero =>
      rw [zpow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]
      simp
    | succ n ih =>
      rw [_root_.zpow_add, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih]
      have hUc : ((U c : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![1, c; 0, 1] := rfl
      rw [hUc, hmul]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> push_cast <;> ring
    | pred n ih =>
      rw [_root_.zpow_sub, zpow_one, Matrix.SpecialLinearGroup.coe_mul, ih,
        Matrix.SpecialLinearGroup.coe_inv]
      have hUc : ((U c : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![1, c; 0, 1] := rfl
      rw [hUc, Matrix.adjugate_fin_two_of]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
  -- Dirichlet approximation of √2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 : ℝ) / ε < n := exists_nat_gt _
  have hnpos : 0 < n := by
    have h1 : (0 : ℝ) < 1 / ε := div_pos (by norm_num) hε
    exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hbound : (1 : ℝ) / (n + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h2 : (1 : ℝ) / ε < (n : ℝ) + 1 := by
      have h3 : (1 : ℝ) / ε < (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ hε] at h2
    linarith
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le √2 hnpos
  have hlt : |(-j : ℝ) + (k : ℝ) * √2| < ε := by
    rw [show (-j : ℝ) + (k : ℝ) * √2 = (k : ℝ) * √2 - j by ring]
    exact lt_of_le_of_lt hjk hbound
  have hne : (-j : ℝ) + (k : ℝ) * √2 ≠ 0 := by
    intro h
    have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hk0
    have hsq : (↑(j / k : ℚ) : ℝ) = √2 := by
      push_cast
      rw [div_eq_iff hk0']
      linarith
    exact irrational_sqrt_two ⟨j / k, hsq⟩
  have hg : (((U 1) ^ (-j) * (U √2) ^ k : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, (-j : ℝ) + (k : ℝ) * √2; 0, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hz 1 (-j), hz √2 k, hmul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> push_cast <;> ring
  refine ⟨(U 1) ^ (-j) * (U √2) ^ k, ?_, ?_, ?_⟩
  · apply Subgroup.mul_mem
    · apply Subgroup.zpow_mem
      apply Subgroup.subset_closure
      exact Or.inl rfl
    · apply Subgroup.zpow_mem
      apply Subgroup.subset_closure
      exact Or.inr rfl
  · intro hg1
    have h2 := congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      (x : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hg1
    rw [hg, Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two] at h2
    simp at h2
    exact hne h2
  · intro i j
    fin_cases i <;> fin_cases j <;> rw [hg] <;>
      simp [Matrix.one_fin_two] <;>
      first | exact hlt | exact hε
