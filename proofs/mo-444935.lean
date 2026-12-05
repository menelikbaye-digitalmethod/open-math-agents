import OMAStatements.S_mo_444935
import Mathlib
open OMA.S_mo_444935
private lemma root {p : ℕ} [Fact p.Prime] {a b : ℤ} {s t : ZMod p}
    (h : (↑a : ZMod p) + ↑b * s = 0) (k : (↑a : ZMod p) + ↑b * t = 0) (ne : s ≠ t) : (b : ZMod p) = 0 := by
  have z : (b : ZMod p) * (s-t) = 0 := by linear_combination h-k
  exact (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
private lemma collide {p : ℕ} [Fact p.Prime] (u v : Word) {s t : ZMod p} (ne : s ≠ t)
    (h : value p s u = value p s v) (k : value p t u = value p t v) : ∀ r, value p r u = value p r v := by
  let a := v.1-u.1
  let b := v.2-u.2
  have eqv (r : ZMod p) : value p r u = value p r v ↔ (↑p : ℤ)^2 ∣ a+b*(r.val : ℤ) ∧ (↑p : ℤ) ∣ b := by
    unfold value
    rw [Prod.mk.injEq]
    push_cast
    have e (w : Word) : ((w.1+w.2*(r.val : ℤ) : ℤ) : ZMod (p^2)) = ↑w.1 + ↑w.2 * ↑r.val := by push_cast; rfl
    rw [← e u, ← e v, ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    dsimp [a,b]; ring_nf
  obtain ⟨hs,c,hc⟩ := (eqv s).mp h
  have ht := ((eqv t).mp k).1
  have hd : (↑p : ℤ) ∣ a := by
    have hd' : (↑p : ℤ) ∣ a+b*(s.val : ℤ) := dvd_trans (by exact dvd_pow_self _ (by decide : 2 ≠ 0)) hs
    exact (dvd_add_left (dvd_mul_of_dvd_left ⟨c,hc⟩ _)).mp hd'
  obtain ⟨d,hd⟩ := hd
  have pp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have red (r : ZMod p) : (↑p : ℤ)^2 ∣ a+b*(r.val : ℤ) ↔ (d : ZMod p)+↑c*r=0 := by
    rw [hd,hc, pow_two, show (↑p : ℤ)*d+↑p*c*(r.val : ℤ) = ↑p*(d+c*(r.val : ℤ)) by ring, mul_dvd_mul_iff_left pp, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  have cz := root ((red s).mp hs) ((red t).mp ht) ne
  intro r; apply (eqv r).mpr; refine ⟨(red r).mpr ?_, ⟨c,hc⟩⟩
  simpa [cz] using (red s).mp hs
 theorem OMA.solution : type_of% @OMA.S_mo_444935.main := by
  classical
  intro p hp t
  induction t with
  | out w =>
    apply Finset.card_le_one.mpr
    intro s hs t ht
    by_contra ne
    have get (r : ZMod p) (hr : r ∈ wins p (.out w)) : (w.1 : ZMod p)+↑w.2*r=0 ∧ (w.2 : ZMod p) ≠ 0 := by
      obtain ⟨h,k⟩ := (Finset.mem_filter.mp hr).2
      refine ⟨?_, k⟩
      have z := congrArg Prod.fst h
      change p • ((w.1 : ZMod (p^2))+↑w.2*↑(r.val : ℤ)) = 0 at z
      rw [nsmul_eq_mul] at z
      have zz : (((p : ℤ)*(w.1+w.2*(r.val : ℤ)) : ℤ) : ZMod (p^2)) = 0 := by
        push_cast
        simpa using z
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at zz
      push_cast at zz
      rw [pow_two, mul_dvd_mul_iff_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0), ← ZMod.intCast_zmod_eq_zero_iff_dvd] at zz
      simpa using zz
    exact (get s hs).2 (root (get s hs).1 (get t ht).1 ne)
  | test u v y n iy inn =>
    let E := Finset.univ.filter fun s => value p s u = value p s v
    by_cases all : ∀ s, value p s u = value p s v
    · have eq : wins p (.test u v y n) = wins p y := by ext; simp [wins, Tree.run, all]
      rw [eq]; change _ ≤ max _ _ + 1 + 1; omega
    · have small : E.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro a ha b hb; by_contra ne
        exact all (collide u v ne (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      have sub : wins p (.test u v y n) ⊆ wins p n ∪ E := by
        intro s hs; by_cases h : value p s u = value p s v
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        · apply Finset.mem_union_left; simpa [wins,Tree.run,h] using hs
      have := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      change _ ≤ max _ _ + 1 + 1; omega
