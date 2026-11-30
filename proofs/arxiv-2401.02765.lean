import OMAStatements.S_arxiv_2401_02765

open OMA.S_arxiv_2401_02765

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_02765.main := by
  refine ⟨?_, ?_⟩
  · intro V _ G _ h2 hD
    classical
    obtain ⟨D, hDom, hDcard⟩ := hD
    have hcover : (Finset.univ : Finset V) ⊆ D.biUnion (fun v => insert v (G.neighborFinset v)) := by
      intro w _
      obtain ⟨v, hvD, hwv⟩ := hDom w
      refine Finset.mem_biUnion.2 ⟨v, hvD, ?_⟩
      rcases hwv with hwv | hadj
      · rw [hwv]
        exact Finset.mem_insert_self v _
      · exact Finset.mem_insert_of_mem (G.mem_neighborFinset v w |>.2 hadj)
    have hcard : Fintype.card V ≤ D.card * (G.maxDegree + 1) := by
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ (D.biUnion (fun v => insert v (G.neighborFinset v))).card := Finset.card_le_card hcover
        _ ≤ ∑ v ∈ D, (insert v (G.neighborFinset v)).card := Finset.card_biUnion_le
        _ ≤ ∑ v ∈ D, (G.maxDegree + 1) := by
            refine Finset.sum_le_sum fun v _ => ?_
            calc (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
                  Finset.card_insert_le _ _
              _ = G.degree v + 1 := by rw [G.card_neighborFinset_eq_degree]
              _ ≤ G.maxDegree + 1 := Nat.add_le_add_right (G.degree_le_maxDegree v) 1
        _ = D.card * (G.maxDegree + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hn0 : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have hk : (D.card : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
      calc (D.card : ℝ) ^ 2 = (D.card : ℝ) * (D.card : ℝ) := by ring
        _ ≤ ((D.card * D.card : ℕ) : ℝ) := by exact_mod_cast le_refl _
        _ ≤ (((Fintype.card V).sqrt * (Fintype.card V).sqrt : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul hDcard hDcard
        _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.sqrt_le _
    have hineq : (Fintype.card V : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) * ((G.maxDegree + 1 : ℕ) : ℝ) :=
      le_trans (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_right hk (by positivity))
    have hsqrt : Real.sqrt (Fintype.card V : ℝ) ≤ ((G.maxDegree + 1 : ℕ) : ℝ) := by
      have h2 : Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ)
          ≤ Real.sqrt (Fintype.card V : ℝ) * ((G.maxDegree + 1 : ℕ) : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ Fintype.card V)]
        exact hineq
      exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.2 hn0)
    rw [Int.ceil_le]
    push_cast
    simpa using hsqrt
  · refine ⟨{0, 2}, ?_, ?_, ?_⟩
    · intro w
      fin_cases w
      · exact ⟨0, by simp, Or.inl rfl⟩
      · exact ⟨0, by simp, Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)⟩
      · exact ⟨2, by simp, Or.inl rfl⟩
      · exact ⟨2, by simp, Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)⟩
      · exact ⟨0, by simp, Or.inr (by rw [SimpleGraph.cycleGraph_adj]; decide)⟩
    · rw [show (5:ℕ).sqrt = 2 by norm_num]
      simp
    · rw [show ((SimpleGraph.cycleGraph 5).maxDegree : ℤ) + 1 = 3 by decide]
      rw [Int.ceil_eq_iff]
      constructor
      · rw [Real.lt_sqrt (by norm_num)]; norm_num
      · rw [Real.sqrt_le_iff]; norm_num
