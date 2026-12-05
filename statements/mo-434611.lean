import Mathlib

namespace OMA.S_mo_434611

structure CommonEmbedding (X Y : Type) [MetricSpace X] [MetricSpace Y] where
  Ambient : Type
  metric : MetricSpace Ambient
  left : X → Ambient
  right : Y → Ambient
  left_isometry : letI := metric; Isometry left
  right_isometry : letI := metric; Isometry right

noncomputable def separation {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : CommonEmbedding X Y) : ENNReal := by
  letI := e.metric
  exact Metric.hausdorffEDist (Set.range e.left) (Set.range e.right)

/-- A common embedding achieves the extended Gromov–Hausdorff distance
if it minimizes Hausdorff distance among all common embeddings. -/
def AchievesDistance (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∃ e : CommonEmbedding X Y, ∀ f : CommonEmbedding X Y, separation e ≤ separation f

/-- MathOverflow 434611. Among complete metric spaces, if Y achieves
distance to every Z for which X achieves distance to Z, does compactness of X
imply compactness of Y? -/
theorem main :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
      [CompleteSpace X] [CompleteSpace Y],
      CompactSpace X →
      (∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
        AchievesDistance X Z → AchievesDistance Y Z) → CompactSpace Y := by
  sorry

end OMA.S_mo_434611
