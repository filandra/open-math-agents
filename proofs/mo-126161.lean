import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨(Finset.Icc 1 m).product (Finset.Icc 1 n), ?_, ?_⟩
  · simp [Finset.card_product, Nat.card_Icc]
  · intro z hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp hy
    have h1 : (2*n+1)*z.1 ≤ (2*n+1)*m := Nat.mul_le_mul_left _ hx2
    have h2 : (2*m+1)*z.2 ≤ (2*m+1)*n := Nat.mul_le_mul_left _ hy2
    have key : (2*m+1)*(2*n+1) = (2*n+1)*m + (2*m+1)*n + (m + n + 1) := by ring
    refine ⟨by omega, by omega, by omega⟩
