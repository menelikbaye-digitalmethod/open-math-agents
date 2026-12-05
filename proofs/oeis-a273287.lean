import OMAStatements.S_oeis_a273287

namespace NB49A273287

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem smallCheck : ∀ a b c : Fin 27,
    (a.val ^ 3 + 2 * b.val ^ 3 + 3 * c.val ^ 3) % 27 = 18 →
    (a.val * b.val * c.val) % 3 ≠ 0 := by
  decide +kernel

def divisorsInRange (t : ℕ) : List ℕ :=
  (List.range' 1 1295).filter (fun d => t ^ 3 % d == 0)

def check (t : ℕ) : Bool :=
  if t % 3 = 0 then true else
    let ds := divisorsInRange t
    ds.all (fun x => ds.all (fun y =>
      if t ^ 3 % (x * y) = 0 then
        let z := t ^ 3 / (x * y)
        if z < 1296 then
          decide ((x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) % 1296 ≠ 1044)
        else true
      else true))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockCheck (b : ℕ) (hb : b < 81) :
    (List.range' (16 * b) 16).all check = true := by
  interval_cases b <;> decide +kernel

theorem checkAll (t : ℕ) (ht : t < 1296) : check t = true := by
  have hb : t / 16 < 81 := by omega
  have hm : t ∈ List.range' (16 * (t / 16)) 16 := by
    apply List.mem_range'_1.mpr
    omega
  exact List.all_eq_true.mp (blockCheck (t / 16) hb) t hm

theorem productMod (x y z : ℕ)
    (hr : (x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) % 1296 = 1044) :
    (x * y * z) % 3 ≠ 0 := by
  have hfull : x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 ≡ 1044 [MOD 1296] := by
    change (x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) % 1296 = 1044 % 1296
    rw [hr] <;> decide
  have h27 := Nat.ModEq.of_dvd (by decide : 27 ∣ 1296) hfull
  have hred := (((Nat.mod_modEq x 27).pow 3).add
    (((Nat.mod_modEq y 27).pow 3).mul_left 2)).add
    (((Nat.mod_modEq z 27).pow 3).mul_left 3)
  have hres := hred.trans h27
  have hs : ((x % 27) ^ 3 + 2 * (y % 27) ^ 3 + 3 * (z % 27) ^ 3) % 27 = 18 := hres
  have hsmall := smallCheck
    ⟨x % 27, Nat.mod_lt _ (by decide)⟩
    ⟨y % 27, Nat.mod_lt _ (by decide)⟩
    ⟨z % 27, Nat.mod_lt _ (by decide)⟩ hs
  change ((x % 27) * (y % 27) * (z % 27)) % 3 ≠ 0 at hsmall
  have hp := ((Nat.mod_modEq x 27).mul (Nat.mod_modEq y 27)).mul (Nat.mod_modEq z 27)
  have hp' := Nat.ModEq.of_dvd (by decide : 3 ∣ 27) hp
  change ((x % 27) * (y % 27) * (z % 27)) % 3 = (x * y * z) % 3 at hp'
  rw [← hp']
  exact hsmall

theorem divisorMem (t d : ℕ) (hd0 : 0 < d) (hd : d < 1296)
    (hdvd : d ∣ t ^ 3) : d ∈ divisorsInRange t := by
  unfold divisorsInRange
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_range'_1.mpr
    omega
  · simp [Nat.mod_eq_zero_of_dvd hdvd]

theorem contradiction (x y z t : ℕ)
    (hx : x < 1296) (hy : y < 1296) (hz : z < 1296)
    (hp : x * y * z = t ^ 3)
    (hr : (x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) % 1296 = 1044) : False := by
  have hprod := productMod x y z hr
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hprod (by simp [h]))
  have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hprod (by simp [h]))
  have ht3 : t % 3 ≠ 0 := by
    intro h
    apply hprod
    rw [hp, Nat.pow_mod, h] <;> decide
  have htBound : t ^ 3 ≤ 1295 ^ 3 := calc
    t ^ 3 = x * y * z := hp.symm
    _ ≤ 1295 * 1295 * 1295 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    _ = 1295 ^ 3 := by rfl
  have ht : t < 1296 := by
    by_contra! h
    have hbad : (1296 : ℕ) ^ 3 ≤ 1295 ^ 3 :=
      (Nat.pow_le_pow_left h 3).trans htBound
    exact (by decide : ¬ (1296 : ℕ) ^ 3 ≤ 1295 ^ 3) hbad
  have hxd : x ∣ t ^ 3 := ⟨y * z, by rw [← hp, Nat.mul_assoc]⟩
  have hyd : y ∣ t ^ 3 := ⟨x * z, by rw [← hp]; ac_rfl⟩
  have hxmem := divisorMem t x hx0 hx hxd
  have hymem := divisorMem t y hy0 hy hyd
  have hc := checkAll t ht
  unfold check at hc
  rw [if_neg ht3] at hc
  have hc1 := List.all_eq_true.mp hc x hxmem
  have hc2 := List.all_eq_true.mp hc1 y hymem
  have hdiv : t ^ 3 % (x * y) = 0 :=
    Nat.mod_eq_zero_of_dvd (show x * y ∣ t ^ 3 from ⟨z, hp.symm⟩)
  have hquot : t ^ 3 / (x * y) = z := by
    rw [← hp, Nat.mul_div_cancel_left _ (Nat.mul_pos hx0 hy0)]
  change (if t ^ 3 % (x * y) = 0 then
      let w := t ^ 3 / (x * y)
      if w < 1296 then
        decide ((x ^ 3 + 2 * y ^ 3 + 3 * w ^ 3) % 1296 ≠ 1044)
      else true
    else true) = true at hc2
  rw [if_pos hdiv] at hc2
  dsimp only at hc2
  rw [hquot, if_pos hz] at hc2
  exact (of_decide_eq_true hc2) hr

end NB49A273287

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a273287.main) := by
  intro h
  obtain ⟨x, y, z, hx, hy, hz, ⟨t, hp⟩, hr⟩ :=
    h 1296 (by decide) 1044 (by decide)
  exact NB49A273287.contradiction x y z t hx hy hz hp hr
