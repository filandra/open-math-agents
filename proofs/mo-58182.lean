import OMAStatements.S_mo_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M h
  have key : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = (Complex.exp c) ^ k :=
    fun k => Complex.exp_nat_mul c k
  have hsub : N + M + 1 - N = M + 1 := by omega
  rw [Finset.sum_Ico_eq_sum_range, hsub]
  simp_rw [key]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      Complex.exp c ^ (N + k) = Complex.exp c ^ N * Complex.exp c ^ k :=
    fun k _ => pow_add _ _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq h]
  have hx : Complex.exp c - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  rw [show N + M + 1 = N + (M + 1) from rfl, pow_add]
  ring
