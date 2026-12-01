import OMAStatements.S_arxiv_2508_12070



theorem OMA.solution : type_of% @OMA.S_arxiv_2508_12070.main := by
  classical
  intro V _ family p h
  haveI : Fintype V := Fintype.ofFinite V
  haveI : DecidableEq V := Classical.decEq V
  obtain ⟨H, hHfam, hHcol⟩ := h
  obtain ⟨χ⟩ := hHcol
  set c : V → Fin (p + 1) := fun v => ⟨min (χ v).val p, by omega⟩ with hc_def
  have hcval : ∀ v : V, (c v).val = min (χ v).val p := fun v => rfl
  have hadj_symm : Std.Symm (fun x y : V => H.Adj x y ∧ c x = c y) :=
    ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  have hadj_irrefl : Std.Irrefl (fun x y : V => H.Adj x y ∧ c x = c y) :=
    ⟨fun x h => H.loopless.irrefl x h.1⟩
  set M₀ : SimpleGraph V := ⟨fun x y => H.Adj x y ∧ c x = c y, hadj_symm, hadj_irrefl⟩ with hM₀_def
  have hval : ∀ x y : V, H.Adj x y → c x = c y → (c x).val = p := by
    intro x y hxy hceq
    have hmin : min (χ x).val p = min (χ y).val p := by
      rw [← hcval x, ← hcval y, hceq]
    rcases lt_or_ge (min (χ x).val p) p with hlt | hge
    · have hx : (χ x).val = min (χ x).val p := by
        rcases le_or_gt (χ x).val p with hle | hlt2
        · exact (min_eq_left hle).symm
        · exact (ne_of_lt hlt (min_eq_right hlt2.le)).elim
      have hlt' : min (χ y).val p < p := by rw [← hmin]; exact hlt
      have hy : (χ y).val = min (χ y).val p := by
        rcases le_or_gt (χ y).val p with hle | hlt2
        · exact (min_eq_left hle).symm
        · exact (ne_of_lt hlt' (min_eq_right hlt2.le)).elim
      have hxy' : χ x = χ y := Fin.ext (by rw [hx, hy, hmin])
      exact absurd hxy' (χ.map_rel' hxy)
    · exact le_antisymm (min_le_right _ _) hge
  have hdec : OMA.S_arxiv_2508_12070.AdmitsDecomposition family p M₀ := by
    refine ⟨H, hHfam, c, ?_⟩
    intro x y hxy hceq
    exact ⟨hval x y hxy hceq, hxy, hceq⟩
  have hM₀bip : M₀.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if (χ v).val = p then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have hxge : p ≤ (χ x).val :=
      min_eq_right_iff.mp (by rw [← hcval x]; exact hval x y hxy.1 hxy.2)
    have hcy : (c y).val = p := by rw [← hxy.2]; exact hval x y hxy.1 hxy.2
    have hyge : p ≤ (χ y).val := min_eq_right_iff.mp (by rw [← hcval y]; exact hcy)
    have hxlt : (χ x).val < p + 2 := (χ x).is_lt
    have hylt : (χ y).val < p + 2 := (χ y).is_lt
    have hne : χ x ≠ χ y := χ.map_rel' hxy.1
    by_contra hcol
    by_cases hx : (χ x).val = p
    · have hy : (χ y).val = p := by
        by_contra hy
        rw [if_pos hx, if_neg hy] at hcol
        exact zero_ne_one hcol
      exact hne (Fin.ext (by rw [hx, hy]))
    · have hy : (χ y).val ≠ p := by
        by_contra hy
        rw [if_neg hx, if_pos hy] at hcol
        exact one_ne_zero hcol
      have hx' : (χ x).val = p + 1 := by omega
      have hy' : (χ y).val = p + 1 := by omega
      exact hne (Fin.ext (by rw [hx', hy']))
  set T : Set (SimpleGraph V) := {M | OMA.S_arxiv_2508_12070.AdmitsDecomposition family p M ∧ M ≤ M₀} with hT_def
  have hTfin : T.Finite := Set.Finite.subset Set.finite_univ (by intro M _; trivial)
  have hTne : T.Nonempty := ⟨M₀, hdec, le_refl M₀⟩
  obtain ⟨M, hM, hmin⟩ := Set.exists_min_image T (fun G => G.edgeFinset.card) hTfin hTne
  have hPM : OMA.S_arxiv_2508_12070.AdmitsDecomposition family p M := hM.1
  have hMle : M ≤ M₀ := hM.2
  refine ⟨M, ⟨hPM, ?_⟩, ?_⟩
  · intro N hPN hNle
    have hNT : N ∈ T := ⟨hPN, le_trans hNle hMle⟩
    have h1 : M.edgeFinset.card ≤ N.edgeFinset.card := hmin N hNT
    have hsub : N.edgeFinset ⊆ M.edgeFinset := SimpleGraph.edgeFinset_subset_edgeFinset.mpr hNle
    have h2 : N.edgeFinset.card ≤ M.edgeFinset.card := Finset.card_le_card hsub
    have h3 : N.edgeFinset = M.edgeFinset := Finset.eq_of_subset_of_card_le hsub h1
    have h4 : N = M := SimpleGraph.edgeFinset_inj.mp h3
    rw [h4]
  · exact SimpleGraph.Colorable.mono_left hMle hM₀bip
