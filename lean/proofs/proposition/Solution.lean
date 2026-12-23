import Target

private theorem chenReturn : chenOrbit 11 = 5 := by decide +kernel

private theorem noEarlyReturn :
    ((List.range' 1 10).all fun j => decide (chenOrbit j ≠ 5)) = true := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, chenReturn, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro j pos upper
    have mem : j ∈ List.range' 1 10 :=
      List.mem_range'.2 ⟨j-1, by omega, by omega⟩
    exact of_decide_eq_true (List.all_eq_true.mp noEarlyReturn j mem)
  · intro i
    unfold chenOrbit
    rw [Function.iterate_add_apply]
    change (chenStep 2)^[i] (chenOrbit 11) = (chenStep 2)^[i] 5
    rw [chenReturn]
