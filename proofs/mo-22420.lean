import OMAStatements.S_mo_22420

open OMA.S_mo_22420

private lemma sa00 : (Fin.succAbove (0 : Fin 4) 0) = 1 := by decide
private lemma sa01 : (Fin.succAbove (0 : Fin 4) 1) = 2 := by decide
private lemma sa02 : (Fin.succAbove (0 : Fin 4) 2) = 3 := by decide
private lemma sa10 : (Fin.succAbove (1 : Fin 4) 0) = 0 := by decide
private lemma sa11 : (Fin.succAbove (1 : Fin 4) 1) = 2 := by decide
private lemma sa12 : (Fin.succAbove (1 : Fin 4) 2) = 3 := by decide
private lemma sa20 : (Fin.succAbove (2 : Fin 4) 0) = 0 := by decide
private lemma sa21 : (Fin.succAbove (2 : Fin 4) 1) = 1 := by decide
private lemma sa22 : (Fin.succAbove (2 : Fin 4) 2) = 3 := by decide
private lemma sa30 : (Fin.succAbove (3 : Fin 4) 0) = 0 := by decide
private lemma sa31 : (Fin.succAbove (3 : Fin 4) 1) = 1 := by decide
private lemma sa32 : (Fin.succAbove (3 : Fin 4) 2) = 2 := by decide

private lemma c4 : catalan 4 = 14 := by
  norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

theorem OMA.solution : type_of% @OMA.S_mo_22420.main := by
  intro n hn p hp
  rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
  have hp := Finset.mem_range.mp hp
  interval_cases n <;> interval_cases p <;>
    (first
      | rw [Matrix.det_fin_one, Matrix.det_fin_one]
      | rw [Matrix.det_fin_two, Matrix.det_fin_two]
      | rw [Matrix.det_fin_three, Matrix.det_fin_three]
      | rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero])
    <;> simp [a, H, base, catalan_zero, catalan_one, catalan_two, catalan_three, c4,
        Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.submatrix_apply, Matrix.det_fin_three, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_four, sa00, sa01, sa02, sa10, sa11, sa12, sa20, sa21, sa22, sa30, sa31,
        sa32, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    <;> (norm_num <;> try decide)
