import OMAStatements.S_mo_347466
import Mathlib
open OMA.S_mo_347466
private theorem mulb {a b u v : ℕ} (h : a.size ≤ u) (k : b.size ≤ v) : a*b < 2^(u+v) := by
  rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp h) (Nat.size_le.mp k).le (by positivity)
private theorem plusw (x y : Fr) : (x.plus y).width ≤ x.width+y.width+1 := by
  have a := mulb (le_max_left x.n.size x.d.size) (le_max_right y.n.size y.d.size)
  have b := mulb (le_max_right x.n.size x.d.size) (le_max_left y.n.size y.d.size)
  have c := mulb (le_max_right x.n.size x.d.size) (le_max_right y.n.size y.d.size)
  simp only [Fr.width, Fr.plus, max_le_iff, Nat.size_le, pow_succ]; constructor <;> omega
private theorem plusv (x y : Fr) : (x.plus y).val = x.val + y.val := by
  have hx : (x.d : ℚ) ≠ 0 := by exact_mod_cast x.pos.ne'
  have hy : (y.d : ℚ) ≠ 0 := by exact_mod_cast y.pos.ne'
  simp [Fr.val, Fr.plus, div_add_div _ _ hx hy]
private theorem test (x y : Fr) : x.leTest y = true ↔ x.val ≤ y.val := by
  have hx : (0:ℚ) < x.d := by exact_mod_cast x.pos
  have hy : (0:ℚ) < y.d := by exact_mod_cast y.pos
  simp only [Fr.leTest, decide_eq_true_eq, Fr.val, div_le_div_iff₀ hx hy]; norm_cast
private theorem sqb {a b c d : ℕ} (h : a < c) (k : b < d) : (a+b+1)^2 ≤ (d+c)^2 := Nat.pow_le_pow_left (by omega) _
private theorem stepRow (a b : ℕ) : 16*a^3 + 16*(a+(b+1))^2 ≤ 16*(a+(b+1))^3 := by
  nlinarith only [Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a^2*b), Nat.zero_le (a*b^2), Nat.zero_le (a*b), Nat.zero_le (b^3), Nat.zero_le (a^2), Nat.zero_le (b^2)]
private theorem stepSite (a b : ℕ) (h : 0 < b) : 128*a^3+16*b^3+16*(a+b)^2 ≤ 128*(a+b)^3 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [Nat.succ_eq_add_one]; nlinarith only [Nat.zero_le (a^2*k), Nat.zero_le (a*k^2), Nat.zero_le (a*k), Nat.zero_le (a^2), Nat.zero_le a, Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]
private theorem row (x : Fr) (xs : List Fr) :
  (total x xs).1.val = x.val + (xs.map Fr.val).sum ∧
  (total x xs).1.width < encodeBits x xs ∧ (total x xs).2 ≤ 16*(encodeBits x xs)^3 := by
  induction xs with
  | nil => simp [encodeBits,total] <;> nlinarith only [Nat.zero_le x.width, Nat.zero_le (x.width^2), Nat.zero_le (x.width^3)]
  | cons y ys ih =>
    obtain ⟨hv,hw,hc⟩ := ih
    have he : encodeBits x (y::ys) = encodeBits x ys + (y.width+1) := by simp [encodeBits,add_assoc,add_left_comm,add_comm]
    have hp := plusw y (total x ys).1
    simp only [he,total,List.map_cons,List.sum_cons,plusv,hv]
    refine ⟨by ring,lt_of_le_of_lt hp (by omega),?_⟩
    unfold charge
    have hh := sqb (Nat.lt_succ_self y.width) hw
    exact (add_le_add hc (Nat.mul_le_mul_left 16 hh)).trans (stepRow _ _)
private theorem solve (s : Site) (ts : List Site) :
  let r := best s ts
  let B := siteBits s + (ts.map siteBits).sum
  r.1.1 ∈ s::ts ∧ r.1.2.val = r.1.1.cost ∧ (∀ t ∈ s::ts, r.1.2.val ≤ t.cost) ∧ r.1.2.width < B ∧ r.2 ≤ 128*B^3 := by
  dsimp only
  induction ts with
  | nil =>
    obtain ⟨v,w,c⟩ := row s.fee s.clients
    simp only [best,List.map_nil,List.sum_nil,add_zero,List.mem_singleton,forall_eq,siteBits,Site.cost,v,le_refl,true_and,w]; omega
  | cons t ts ih =>
    obtain ⟨hm,hv,hl,hw,hc⟩ := ih
    obtain ⟨tv,tw,tc⟩ := row t.fee t.clients
    change (total t.fee t.clients).1.val = t.cost at tv
    change (total t.fee t.clients).1.width < siteBits t at tw
    change (total t.fee t.clients).2 ≤ 16*(siteBits t)^3 at tc
    let B := siteBits s + (ts.map siteBits).sum
    change _ < B at hw
    change _ ≤ 128*B^3 at hc
    have ee : siteBits s + ((t::ts).map siteBits).sum = B+siteBits t := by simp [B,add_assoc,add_left_comm,add_comm]
    have hh := sqb tw hw
    have cb := (add_le_add (add_le_add hc tc) (Nat.mul_le_mul_left 16 hh)).trans (stepSite B (siteBits t) (Nat.zero_lt_of_lt tw))
    simp only [ee,best]
    split <;> rename_i h
    · have hh' := (test _ _).mp h
      refine ⟨by simp,tv,?_,tw.trans_le (Nat.le_add_left _ _),cb⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · exact hh'.trans (hl x (by simp [e]))
      · rcases List.mem_cons.mp e with e | e
        · simpa [e] using tv.le
        · exact hh'.trans (hl x (by simp [e]))
    · have hh' := le_of_not_ge (fun h' => h ((test _ _).mpr h'))
      refine ⟨?_,hv,?_,hw.trans_le (Nat.le_add_right _ _),cb⟩
      · simp only [List.mem_cons] at hm ⊢; tauto
      · intro x hx
        rcases List.mem_cons.mp hx with e | e
        · exact hl x (by simp [e])
        · rcases List.mem_cons.mp e with e | e
          · simpa [e,tv] using hh'
          · exact hl x (by simp [e])
theorem OMA.solution : type_of% @OMA.S_mo_347466.main := by
  intro s ts
  obtain ⟨a,b,c,_,d⟩ := solve s ts
  exact ⟨a,b,c,d⟩
