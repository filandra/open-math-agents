import OMAStatements.S_oeis_a181123

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  refine ⟨⟨13, by norm_num, ?_⟩, ?_⟩
  · exact ⟨8, 7, by norm_num, by norm_num, by norm_num⟩
  · intro z hz hcon
    obtain ⟨x, y, hy, hxy, h⟩ := hcon
    have hle : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hxy 3
    have hkey := fermatLastTheoremThree z y x (by omega) (by omega) (by omega)
    exact hkey (by omega)
