import OMAStatements.S_oeis_a309573
import Mathlib

/-!
# Infinitely many counterexamples to A309573

The previously identified radius 165 extends to a family of radii 165·2^j.
We derive an exact formula for the positions along each shell of the registered
spiral. Parity descent reduces all points on the scaled circles to the twelve
points on the base circle, so the sum of their labels is 993168·4^j. A binary
shift scales the registered carryless product by the same factor of four.
The counterexample at radius 165 was also checked by #131501 and #157736.
-/

namespace SpiralScaling

open OMA.S_oeis_a309573
open Finset

private theorem append_run (r : ℕ) :
    moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ, List.flatMap_append]

private theorem run_extension {r s : ℕ} (h : r ≤ s) :
    ∃ l, moves s = moves r ++ l := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ s _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ List.replicate (s/2+1) (dir s), by rw [append_run, hl, List.append_assoc]⟩

private theorem run_length_ge (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [append_run, List.length_append, List.length_replicate]
    omega

private theorem prefix_position {r k : ℕ} (hk : k ≤ (moves r).length) :
    pos k = ((moves r).take k).sum := by
  unfold pos
  rcases le_total r (2*k+2) with h | h
  · obtain ⟨l, hl⟩ := run_extension h
    rw [hl, List.take_append_of_le_length hk]
  · obtain ⟨l, hl⟩ := run_extension h
    have len := run_length_ge (2*k+2)
    rw [hl, List.take_append_of_le_length (by omega : k ≤ (moves (2*k+2)).length)]

private theorem step_on_run (u : ℕ) (t : ℕ) (ht : t ≤ u/2+1) :
    pos ((moves u).length+t) = (moves u).sum + t • dir u := by
  rw [prefix_position (r := u+1), append_run]
  · have hx : (moves u).length ≤ (moves u).length + t := by omega
    simp [List.take_append, List.take_replicate, ht, List.take_of_length_le hx]
  · rw [append_run, List.length_append, List.length_replicate]
    omega

private theorem completed_cycles (r : ℕ) :
    (moves (4*r)).length = 4*r*r + 2*r ∧
    (moves (4*r)).sum = (-(r:ℤ), (r:ℤ)) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have e : 4*(r+1) = 4*r+1+1+1+1 := by omega
    rw [e, append_run, append_run, append_run, append_run]
    simp only [List.length_append, List.length_replicate, List.sum_append, List.sum_replicate,
      ih.1, ih.2]
    have h0 : (4*r)/2+1 = 2*r+1 := by omega
    have h1 : (4*r+1)/2+1 = 2*r+1 := by omega
    have h2 : (4*r+1+1)/2+1 = 2*r+2 := by omega
    have h3 : (4*r+1+1+1)/2+1 = 2*r+2 := by omega
    rw [h0, h1, h2, h3]
    have m0 : (4*r)%4 = 0 := by omega
    have m1 : (4*r+1)%4 = 1 := by omega
    have m2 : (4*r+1+1)%4 = 2 := by omega
    have m3 : (4*r+1+1+1)%4 = 3 := by omega
    constructor
    · ring
    · simp only [dir, m0, m1, m2, m3]
      norm_num
      constructor <;> ring

private theorem shell_anchors (r : ℕ) :
    ((moves (4*r+1)).length = (2*r+1)^2 ∧
      (moves (4*r+1)).sum = ((r:ℤ)+1, (r:ℤ))) ∧
    ((moves (4*r+2)).length + 1 = (2*r+1)^2 + (2*r+2) ∧
      (moves (4*r+2)).sum = ((r:ℤ)+1, -(r:ℤ)-1)) ∧
    ((moves (4*r+3)).length + 1 = (2*r+1)^2 + 2*(2*r+2) ∧
      (moves (4*r+3)).sum = (-(r:ℤ)-1, -(r:ℤ)-1)) ∧
    ((moves (4*r+4)).length + 1 = (2*r+1)^2 + 3*(2*r+2) ∧
      (moves (4*r+4)).sum = (-(r:ℤ)-1, (r:ℤ)+1)) := by
  have ⟨hl, hs⟩ := completed_cycles r
  have l0 : (4*r)/2+1 = 2*r+1 := by omega
  have l1 : (4*r+1)/2+1 = 2*r+1 := by omega
  have l2 : (4*r+2)/2+1 = 2*r+2 := by omega
  have l3 : (4*r+3)/2+1 = 2*r+2 := by omega
  have d0 : dir (4*r) = (1,0) := by unfold dir; rw [show (4*r)%4=0 by omega]; decide
  have d1 : dir (4*r+1) = (0,-1) := by unfold dir; rw [show (4*r+1)%4=1 by omega]; decide
  have d2 : dir (4*r+2) = (-1,0) := by unfold dir; rw [show (4*r+2)%4=2 by omega]; decide
  have d3 : dir (4*r+3) = (0,1) := by unfold dir; rw [show (4*r+3)%4=3 by omega]; decide
  have e (i : ℕ) : moves (4*r+(i+1)) =
      moves (4*r+i) ++ List.replicate ((4*r+i)/2+1) (dir (4*r+i)) := by
    rw [← Nat.add_assoc, append_run]
  simp only [e 3, e 2, e 1, show moves (4*r+1) =
    moves (4*r) ++ List.replicate ((4*r)/2+1) (dir (4*r)) from append_run _,
    List.length_append, List.length_replicate, List.sum_append, List.sum_replicate,
    hl, hs, l0, l1, l2, l3, d0, d1, d2, d3]
  norm_num
  repeat' constructor <;> first | trivial | ring

private def label (r side t : ℕ) : ℕ := (2*r+1)^2 + side*(2*r+2) + t

private def shellPoint (r side t : ℕ) : ℤ × ℤ :=
  let w : ℤ := (r:ℤ) + 1
  let y : ℤ := (r:ℤ) - (t:ℤ)
  match side with
  | 0 => (w, y)
  | 1 => (y, -w)
  | 2 => (-w, -y)
  | _ => (-y, w)

private theorem pos_label (r side t : ℕ) (hs : side < 4) (ht : t < 2*r+2) :
    pos (label r side t) = shellPoint r side t := by
  obtain ⟨⟨l0,s0⟩,⟨l1,s1⟩,⟨l2,s2⟩,⟨l3,s3⟩⟩ := shell_anchors r
  interval_cases side
  · have h := step_on_run (4*r+1) t (by omega)
    rw [l0,s0,show dir (4*r+1)=(0,-1) by simp [dir, show (4*r+1)%4=1 by omega]] at h
    simpa [label, shellPoint, sub_eq_add_neg] using h
  · have h := step_on_run (4*r+2) (t+1) (by omega)
    rw [s1,show dir (4*r+2)=(-1,0) by simp [dir, show (4*r+2)%4=2 by omega]] at h
    rw [show label r 1 t = (moves (4*r+2)).length+(t+1) by unfold label; omega, h]
    simp [shellPoint] <;> omega
  · have h := step_on_run (4*r+3) (t+1) (by omega)
    rw [s2,show dir (4*r+3)=(0,1) by simp [dir, show (4*r+3)%4=3 by omega]] at h
    rw [show label r 2 t = (moves (4*r+3)).length+(t+1) by unfold label; omega, h]
    simp [shellPoint] <;> omega
  · have h := step_on_run (4*r+4) (t+1) (by omega)
    rw [s3,show dir (4*r+4)=(1,0) by simp [dir, show (4*r+4)%4=0 by omega]] at h
    rw [show label r 3 t = (moves (4*r+4)).length+(t+1) by unfold label; omega, h]
    simp [shellPoint] <;> omega

private theorem shell_norm (r side t : ℕ) (hs : side < 4) (ht : t < 2*r+2) :
    (pos (label r side t)).1^2 + (pos (label r side t)).2^2 =
      ((r:ℤ)+1)^2 + ((r:ℤ)-(t:ℤ))^2 := by
  rw [pos_label r side t hs ht]
  interval_cases side <;> simp [shellPoint] <;> ring

private theorem split_shell {k n : ℕ} (hp : 0 < k) (hk : k < (2*n+1)^2) :
    ∃ r < n, ∃ side < 4, ∃ t < 2*r+2, k = label r side t := by
  induction n with
  | zero => norm_num at hk; omega
  | succ n ih =>
    by_cases hn : k < (2*n+1)^2
    · obtain ⟨r,hr,s,hs,t,ht,e⟩ := ih hn
      exact ⟨r, by omega, s, hs, t, ht, e⟩
    · let d := k - (2*n+1)^2
      have hd : k = (2*n+1)^2+d := by dsimp [d]; omega
      have hl : d < 4*(2*n+2) := by nlinarith
      let side := d/(2*n+2)
      let t := d%(2*n+2)
      have he := Nat.mod_add_div d (2*n+2)
      refine ⟨n, by omega, side, (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Nat.mul_comm] using hl),
        t, Nat.mod_lt _ (by omega), ?_⟩
      unfold label
      dsimp [side,t]
      rw [hd]
      nlinarith only [he]

private theorem label_inj {r r' s s' t t' : ℕ}
    (hs : s < 4) (hs' : s' < 4) (ht : t < 2*r+2) (ht' : t' < 2*r'+2)
    (he : label r s t = label r' s' t') :
    r = r' ∧ s = s' ∧ t = t' := by
  have lo : ∀ r s t, (2*r+1)^2 ≤ label r s t := by intros; unfold label; omega
  have hi : ∀ r s t, s < 4 → t < 2*r+2 → label r s t < (2*(r+1)+1)^2 := by
    intro r s t hs ht
    unfold label
    have hh := Nat.mul_le_mul_right (2*r+2) (show s ≤ 3 by omega)
    nlinarith
  have hr : r = r' := by
    rcases lt_trichotomy r r' with h | h | h
    · have hSq := Nat.pow_le_pow_left (show 2*(r+1)+1 ≤ 2*r'+1 by omega) 2
      have h1 := (hi r s t hs ht).trans_le (hSq.trans (lo r' s' t'))
      omega
    · exact h
    · have hSq := Nat.pow_le_pow_left (show 2*(r'+1)+1 ≤ 2*r+1 by omega) 2
      have h1 := (hi r' s' t' hs' ht').trans_le (hSq.trans (lo r s t))
      omega
  subst r'
  unfold label at he
  have hss : s = s' := by
    rcases lt_trichotomy s s' with h | h | h
    · have H := Nat.mul_le_mul_right (2*r+2) (show s+1 ≤ s' by omega)
      nlinarith
    · exact h
    · have H := Nat.mul_le_mul_right (2*r+2) (show s'+1 ≤ s by omega)
      nlinarith
  subst s'
  exact ⟨rfl,rfl,by omega⟩

private theorem even_coordinates {x y z : ℤ} (h : x^2+y^2 = (2*z)^2) :
    x % 2 = 0 ∧ y % 2 = 0 := by
  have f (v : ℤ) : v^2 % 4 = v % 2 := by
    have h2 : 0 ≤ v%4 := Int.emod_nonneg _ (by decide)
    have h4 : v%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    calc
      v^2%4 = (v%4)^2%4 := by simp [pow_two, Int.mul_emod]
      _ = (v%4)%2 := by interval_cases (v%4) <;> decide
      _ = v%2 := by omega
  have he : (x^2+y^2)%4 = 0 := by
    rw [h, show (2*z)^2 = z^2*4 by ring]
    simp
  have hsum : (x%2 + y%2)%4 = 0 := by
    rwa [Int.add_emod, f, f] at he
  omega

private theorem circle_base {x y : ℤ} (hx : 0 < x) (hy : |y| ≤ x)
    (he : x^2+y^2 = 165^2) :
    (x=165 ∧ y=0) ∨ (x=132 ∧ y=99) ∨ (x=132 ∧ y = -99) := by
  have hcert : ∀ i : Fin 166, let z := (165^2-i.val^2).sqrt
      z ≤ i.val → i.val^2+z^2 = 165^2 →
      (i.val=165 ∧ z=0) ∨ (i.val=132 ∧ z=99) := by decide +kernel
  have hx' : x ≤ 165 := by nlinarith [sq_nonneg y]
  have hx'' : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  have H : y.natAbs^2 + x.toNat^2 = 165^2 := by
    have E : (y.natAbs : ℤ)^2 = y^2 := by rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast (show (y.natAbs : ℤ)^2 + (x.toNat : ℤ)^2 = 165^2 by rw [E,hx'']; linarith)
  have hl : y.natAbs ≤ x.toNat := by exact_mod_cast (show (y.natAbs : ℤ) ≤ (x.toNat : ℤ) by rw [Int.natCast_natAbs,hx'']; exact hy)
  have hsq : (165^2-x.toNat^2).sqrt = y.natAbs := by
    rw [show 165^2-x.toNat^2 = y.natAbs^2 by omega, Nat.sqrt_eq']
  have hi : x.toNat < 166 := by omega
  have HH := hcert ⟨x.toNat,hi⟩
  dsimp only at HH
  rw [hsq] at HH
  rcases HH hl (by omega) with h | h <;> omega

private theorem circle_scale {j : ℕ} {x y : ℤ} (hx : 0 < x) (hy : |y| ≤ x)
    (he : x^2+y^2 = (165*2^j)^2) :
    let s : ℤ := 2^j
    (x=165*s ∧ y=0) ∨ (x=132*s ∧ y=99*s) ∨ (x=132*s ∧ y = -99*s) := by
  induction j generalizing x y with
  | zero => simpa using circle_base hx hy (by simpa using he)
  | succ j ih =>
    rw [show (2:ℤ)^(j+1) = 2^j*2 from pow_succ .., show (165:ℤ)*(2^j*2) = 2*(165*2^j) by ring] at he
    obtain ⟨hx2,hy2⟩ := even_coordinates he
    let a := x/2
    let b := y/2
    have ea : x = 2*a := by dsimp [a]; omega
    have eb : y = 2*b := by dsimp [b]; omega
    rw [ea,eb] at he hy
    rw [ea] at hx
    rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ)≤2)] at hy
    have HH := ih (x := a) (y := b) (by omega) (by omega) (by nlinarith)
    dsimp only at HH ⊢
    rw [ea,eb,show (2:ℤ)^(j+1) = 2^j*2 from pow_succ ..]
    rcases HH with h | h | h <;> rcases h with ⟨ha,hb⟩ <;> rw [ha,hb] <;> simp [mul_assoc, mul_comm]

private def radius (s : ℕ) (i : Fin 3) : ℕ := if i = 0 then 165*s-1 else 132*s-1

private def offset (s : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then 165*s-1 else if i = 1 then 33*s-1 else 231*s-1

private def hit (s : ℕ) (ij : Fin 3 × Fin 4) : ℕ := label (radius s ij.1) ij.2.val (offset s ij.1)

private theorem hitBounds {s : ℕ} (hs : 0 < s) (i : Fin 3) :
    radius s i < 165*s ∧ offset s i < 2*radius s i+2 := by
  fin_cases i <;> norm_num [radius,offset] <;> omega

private theorem hitInj {s : ℕ} (hs : 0 < s) : Function.Injective (hit s) := by
  intro i j h
  obtain ⟨hr,hh,ht⟩ := label_inj i.2.isLt j.2.isLt
    (hitBounds hs i.1).2 (hitBounds hs j.1).2 h
  have e : i.1 = j.1 := by
    generalize ei : i.1 = x at hr ht ⊢
    generalize ej : j.1 = y at hr ht ⊢
    fin_cases x <;> fin_cases y <;> norm_num [radius,offset] at hr ht ⊢ <;> omega
  exact Prod.ext e (Fin.ext hh)

private theorem hit_spec (j : ℕ) :
    let s := 2^j
    ((range ((2*(165*s)+1)^2)).filter
      (fun k => (pos k).1^2+(pos k).2^2 = ((165*s : ℕ) : ℤ)^2)) =
      univ.image (hit s) := by
  classical
  dsimp only
  let s : ℕ := 2^j
  change _ = univ.image (hit s)
  have hs : 0 < s := by positivity
  ext k
  simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
  constructor
  · intro ⟨hk,he⟩
    have hp : 0 < k := by
      by_contra hn
      have h0 : k = 0 := by omega
      subst k
      have H : pos 0 = (0,0) := by decide
      rw [H] at he
      norm_num at he
      exact (ne_of_gt (by positivity : (0:ℤ) < (165:ℤ)*(s:ℤ))) (by simpa using he.symm)
    obtain ⟨r,hr,side,hside,t,ht,e⟩ := split_shell hp hk
    subst k
    rw [shell_norm r side t hside ht] at he
    have hnorm : |(r:ℤ)-(t:ℤ)| ≤ (r:ℤ)+1 := by
      rw [abs_le]
      constructor <;> omega
    have H := circle_scale (j := j) (x := (r:ℤ)+1) (y := (r:ℤ)-(t:ℤ))
      (by positivity) hnorm (by exact_mod_cast he)
    change ((r:ℤ)+1=165*(s:ℤ) ∧ (r:ℤ)-(t:ℤ)=0) ∨
      ((r:ℤ)+1=132*(s:ℤ) ∧ (r:ℤ)-(t:ℤ)=99*(s:ℤ)) ∨
      ((r:ℤ)+1=132*(s:ℤ) ∧ (r:ℤ)-(t:ℤ) = -99*(s:ℤ)) at H
    rcases H with h | h | h
    · refine ⟨(0,⟨side,hside⟩),?_⟩
      dsimp [hit,radius,offset]
      have e1 : 165*s-1 = r := by omega
      have e2 : r = t := by omega
      rw [e1,e2]
    · refine ⟨(1,⟨side,hside⟩),?_⟩
      have e1 : 132*s-1 = r := by omega
      have e2 : 33*s-1 = t := by omega
      simp [hit,radius,offset,e1,e2]
    · refine ⟨(2,⟨side,hside⟩),?_⟩
      have e1 : 132*s-1 = r := by omega
      have e2 : 231*s-1 = t := by omega
      simp [hit,radius,offset,e1,e2]
  · rintro ⟨⟨i,side⟩,rfl⟩
    obtain ⟨hr,ht⟩ := hitBounds hs i
    dsimp [hit]
    rw [shell_norm _ _ _ side.isLt ht]
    constructor
    · change label (radius s i) side.val (offset s i) < (2*(165*s)+1)^2
      unfold label
      have hu := Nat.mul_le_mul_right (2*radius s i+2) (show side.val ≤ 3 by omega)
      have hh : (2*(radius s i+1)+1)^2 ≤ (2*(165*s)+1)^2 :=
        Nat.pow_le_pow_left (by omega) 2
      nlinarith
    · change ((radius s i : ℕ) : ℤ)+1 |> fun x =>
        x^2 + ((radius s i : ℤ) - (offset s i : ℤ))^2 = ((165*s : ℕ) : ℤ)^2
      have h1 : 1 ≤ 165*s := by omega
      have h2 : 1 ≤ 132*s := by omega
      have h3 : 1 ≤ 33*s := by omega
      have h4 : 1 ≤ 231*s := by omega
      fin_cases i <;> norm_num [radius,offset,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_sub h3,Nat.cast_sub h4] <;> ring

private theorem circle_total (j : ℕ) : a (165*2^j) = 993168*(2^j)^2 := by
  classical
  have h := hit_spec j
  dsimp only at h
  unfold a
  rw [h, sum_image (hitInj (pow_pos (by decide) _) |>.injOn)]
  let s : ℕ := 2^j
  have hs : 0 < s := by positivity
  change (∑ ij : Fin 3 × Fin 4, hit s ij) = 993168*s^2
  have H1 : 1 ≤ 165*s := by omega
  have H2 : 1 ≤ 132*s := by omega
  have H3 : 1 ≤ 33*s := by omega
  have H4 : 1 ≤ 231*s := by omega
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ, hit,label,radius,offset]
  zify [H1,H2,H3,H4]
  ring

private theorem clmul_shift (x y : ℕ) :
    clmul (x <<< 1) (y <<< 1) = clmul x y <<< 2 := by
  by_cases hy : y = 0
  · subst y
    simp [clmul]
  unfold clmul
  rw [Nat.size_shiftLeft hy, List.range_succ_eq_map]
  simp [List.filter_map, Function.comp_def, List.foldl_map]
  have h (i : ℕ) : ((x <<< 1) <<< (i+1)) = (x <<< i) <<< 2 := by
    simp only [Nat.shiftLeft_eq, pow_succ]
    ring
  simp_rw [h]
  exact List.foldl_hom (fun z : ℕ => z <<< 2) (fun _ _ =>
    Nat.shiftLeft_xor_distrib.symm) (init := 0)

private theorem b_double {m : ℕ} (hm : 0 < m) :
    A277699 (2*m) = 4*A277699 m := by
  unfold A277699 A065621
  have he : (2:ℕ).factorization 2 = 1 := by
    simpa using Nat.factorization_pow_self Nat.prime_two (n := 1)
  rw [Nat.factorization_mul (by decide) hm.ne', Finsupp.add_apply, he]
  have h : (2*m) ^^^ (2*(2*m - 2^(1 + m.factorization 2))) =
      (m ^^^ (2*(m - 2^m.factorization 2))) <<< 1 := by
    rw [Nat.shiftLeft_xor_distrib, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_one,
      pow_add, pow_one, ← Nat.mul_sub, Nat.mul_comm m 2]
    ring_nf
  rw [h, show 2*m = m <<< 1 by simp [Nat.shiftLeft_eq, Nat.mul_comm],
    clmul_shift, Nat.shiftLeft_eq]
  ring

private theorem b_scale (m j : ℕ) (hm : 0 < m) :
    A277699 (m*2^j) = A277699 m*(2^j)^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show m*(2^j*2)=2*(m*2^j) by ring, b_double (by positivity), ih]
    ring

private theorem b_876 : A277699 876 = 993168 := by
  have he : (876:ℕ).factorization 2 = 2 := by
    rw [show (876:ℕ)=2^2*219 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 219)]
  unfold A277699 A065621
  rw [he]
  decide

private theorem b_165 : A277699 165 = 52601 := by
  unfold A277699 A065621
  rw [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 165)]
  decide

/-- Each radius obtained by doubling 165 any number of times violates the equivalence. -/
theorem counterexample_family (j : ℕ) :
    A277699 (876*2^j) = a (165*2^j) ∧ a (165*2^j) ≠ 16 * A277699 (165*2^j) := by
  rw [b_scale 876 j (by decide), b_scale 165 j (by decide), circle_total, b_876, b_165]
  constructor
  · rfl
  · intro h
    have neq : 993168 ≠ 16*52601 := by decide
    rw [← Nat.mul_assoc] at h
    exact neq (Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos (by decide : 0 < (2:ℕ)) j) 2) h)

end SpiralScaling

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309573.main) := by
  intro h
  obtain ⟨left,right⟩ := SpiralScaling.counterexample_family 1
  exact right ((h (165*2^1) (by decide)).mp ⟨876*2^1,by decide,left⟩)
