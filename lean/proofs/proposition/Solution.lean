-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip

private theorem hardinA229582Count_eq (n : ℕ) :
    HardinA229582Target.a n = D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.a n := by
  unfold HardinA229582Target.a
    D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229582Count_eq] using
    D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.result t
