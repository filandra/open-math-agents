import OMAStatements.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y hj
  obtain ⟨j, h, hne⟩ := hj
  have hsum : ∑ i ∈ Finset.univ.erase j, x i = ∑ i ∈ Finset.univ.erase j, y i :=
    Finset.sum_congr rfl fun i hi => hne i (Finset.ne_of_mem_erase hi)
  have hx : ∑ i : Fin n, x i = x j + ∑ i ∈ Finset.univ.erase j, x i :=
    (Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)).symm
  have hy : ∑ i : Fin n, y i = y j + ∑ i ∈ Finset.univ.erase j, y i :=
    (Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)).symm
  rcases h with h | h
  · have hxy : ∑ i : Fin n, x i = ∑ i : Fin n, y i + 1 := by
      rw [hx, hy, hsum, h]; ring
    omega
  · have hxy : ∑ i : Fin n, x i = ∑ i : Fin n, y i - 1 := by
      rw [hx, hy, hsum, h]; ring
    omega
