import OMAReductions.R_OeisA237720_conjecture_1_R1_H2_R1
import Mathlib


/-! Each `n ≤ 7000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_1_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨523, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨523, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨571, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨571, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨601, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨601, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨619, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨619, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨643, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨643, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨499, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨503, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨509, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨521, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨523, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨523, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨541, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨547, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨557, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨563, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨569, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨571, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨571, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨577, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨587, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨593, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨599, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨601, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨601, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨607, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨613, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨617, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨619, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨619, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨631, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨641, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨643, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨643, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨647, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨653, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨659, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨661, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨661, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨673, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨677, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨677, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨677, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨677, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨683, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨691, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨701, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨709, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨719, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨727, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨733, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨739, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨743, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨743, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨743, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨743, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨751, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨757, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨761, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨761, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨761, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨761, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨769, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨3, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨5, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨7, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨11, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨13, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨17, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨19, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨23, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨29, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨31, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨37, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨41, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨43, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨47, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨53, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨59, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨61, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨67, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨71, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨73, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨79, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨83, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨89, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨97, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨101, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨103, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨107, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨109, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨113, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨127, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨131, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨137, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨139, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨149, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨151, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨157, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨163, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨167, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨173, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨179, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨181, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨191, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨193, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨197, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨199, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨211, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨223, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨227, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨229, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨233, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨239, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨241, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨251, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨257, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨263, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨269, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨271, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨277, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨281, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨283, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨293, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨307, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨311, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨313, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨317, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨331, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨337, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨347, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨349, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨353, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨359, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨367, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨373, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨379, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨383, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨389, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨397, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨401, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨409, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨419, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨421, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨431, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨433, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨439, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨443, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨449, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨457, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨461, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨463, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨467, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨479, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨487, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨491, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
  · show 0 < OeisA237720.a _
    unfold OeisA237720.a
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, by norm_num, ?_⟩
    norm_num
