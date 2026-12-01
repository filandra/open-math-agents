import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have h12 : (Finset.Icc 1 4).lcm id = 12 := by decide
  have key : ∀ q ∈ Finset.range 14,
      (q.Prime ∧ ∃ d ∈ Finset.range 13, d ∣ 12 ∧ q = 1 + d) ↔ q ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by
    decide
  ext q
  simp only [Set.mem_ofPred_eq, h12, Finset.mem_coe]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    refine (key (1 + d) (Finset.mem_range.mpr (by omega))).mp
      ⟨hq, d, Finset.mem_range.mpr (by omega), hd, rfl⟩
  · intro hq
    have hq14 : q < 14 := by
      have hmem : q ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    obtain ⟨hq1, d, _, hd, rfl⟩ := (key q (Finset.mem_range.mpr hq14)).mpr hq
    exact ⟨hq1, d, hd, rfl⟩
