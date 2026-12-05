import OMAStatements.S_mo_180692
import Mathlib
open OMA.S_mo_180692

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180692.main) := by
  rintro ⟨b,hb⟩
  let r := min b 0 - 1
  have hr : r < 0 := by dsimp [r]; linarith [min_le_right b 0]
  obtain ⟨u,v,⟨hg,hs⟩,he⟩ := hb r (by dsimp [r]; linarith [min_le_left b 0]) (lp.single 2 (0 : K) (1 : ℂ))
  have eq (k : K) : ((symbol k : ℂ) - r) * u k = (Pi.single (M := fun _ : K => ℂ) 0 1) k := by
    have h := congrArg (fun z : H => z k) he
    change v k - (r : ℂ) * u k = _ at h
    rw [hg] at h
    simpa [sub_mul,lp.single_apply] using h
  have off (k : K) (hk : k ≠ 0) : u k = 0 := by
    have h := eq k
    rw [Pi.single_eq_of_ne hk] at h
    apply (mul_eq_zero.mp h).resolve_left
    have hn : 0 ≤ symbol k := by unfold symbol; positivity
    have hh : symbol k ≠ r := by linarith
    exact sub_ne_zero.mpr (fun heq => hh (Complex.ofReal_injective heq))
  have hz : u (0 : K) = 0 := (hasSum_single (0 : K) off).unique hs
  have h := eq 0
  simp [hz] at h
