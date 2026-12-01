import OMAStatements.S_arxiv_2101_08619

open OMA.S_arxiv_2101_08619

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k hside
  constructor
  · intro h
    obtain ⟨f, flip, hf⟩ := h
    refine ⟨f, flip, ?_⟩
    intro u v huv
    obtain ⟨h1, h2⟩ := hf u v huv
    refine ⟨?_, h2⟩
    intro heq
    exact h1 (by rw [heq])
  · intro h
    obtain ⟨side, hside⟩ := hside
    obtain ⟨f, flip, hf⟩ := h
    refine ⟨fun u => (side u, (f u).2), flip, ?_⟩
    intro u v huv
    obtain ⟨h1, h2⟩ := hf u v huv
    exact ⟨hside u v huv, h2⟩
