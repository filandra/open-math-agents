import OMAStatements.S_mo_352095

set_option maxRecDepth 10000000 in
set_option maxHeartbeats 10000000000 in

open OMA.S_mo_352095

theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
