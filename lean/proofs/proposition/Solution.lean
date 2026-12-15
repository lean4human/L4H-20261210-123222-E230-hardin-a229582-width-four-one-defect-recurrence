-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem hardinA229582Defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rows : List (HardinA229582Target.Row q k)) :
    HardinA229582Target.defects H V rows = DefectTransfer.defects H V rows := by
  have tailDefects_eq (r : HardinA229582Target.Row q k)
      (rs : List (HardinA229582Target.Row q k)) :
      HardinA229582Target.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
    induction rs generalizing r with
    | nil => rfl
    | cons t ts ih =>
      simp only [HardinA229582Target.tailDefects, DefectTransfer.tailDefects, ih t,
        HardinA229582Target.bondDefects, DefectTransfer.bondDefects]
  cases rows with
  | nil => rfl
  | cons r rs =>
    simp only [HardinA229582Target.defects, DefectTransfer.defects, tailDefects_eq r rs,
      HardinA229582Target.bondDefects, DefectTransfer.bondDefects]

private theorem hardinA229582Count_eq (n : ℕ) :
    HardinA229582Target.a n = D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.a n := by
  have horizontal_eq :
      HardinA229582Target.horizontal = HardinA229582Strip.horizontal := rfl
  have antidiagonal_eq :
      HardinA229582Target.antidiagonal = HardinA229582Strip.antidiagonal := rfl
  unfold HardinA229582Target.a
    D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.a
  apply congrArg Finset.card
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardinA229582Defects_eq,
    horizontal_eq, antidiagonal_eq] <;>
    with_unfolding_all rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [hardinA229582Count_eq] using
    D5.S3.StatisticalMechanics.Potts.StripDefects.HardinA229582Strip.result t
