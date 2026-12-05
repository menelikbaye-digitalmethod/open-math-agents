import OMAStatements.S_oeis_a228934

namespace OMA.S_oeis_a228934

def S (t : ℝ) (q : ℤ) := 0<t ∧ t<1/16 ∧ 2*q*t=1+t^2

lemma M (y : ℝ) (q : ℤ) (o : z = x ∨ z = -x) (w : x*q-1 = y) (p : 0 < x := by nlinarith)
    (_ : 2*y < x := by nlinarith) (_ : -2*y < x := by nlinarith) :
    step z = y ∧ (z = -x → digit z = -q) := by
  have r := (abs_eq p.le).2 o
  have : magnitude z = q := by
    rw [magnitude, round_eq_iff, r, Set.mem_Ico, le_div_iff₀ p, div_lt_iff₀ p]; constructor <;> linarith
  exact ⟨by rwa [step, this, r], by rintro rfl; simp [digit, p, this]⟩

lemma K (h : S t q) (r : residual n = -(2*t-t^2)) :
    S (t^2) (2*q^2-1) ∧ residual (n+1+1) = -(2*t^2-(t^2)^2) ∧ a (n+1) = -q ∧ a (n+1+1) = -(4*(q+1)) ∧ 0 < q := by
  obtain ⟨p,l,e⟩ := h
  obtain ⟨f, g⟩ := M (-(t*(1-t)^2/2)) q (.inr r) (by linear_combination (1-t/2)*e)
  obtain ⟨i, j⟩ := M (-(2*t^2-(t^2)^2)) (4*(q+1)) (.inr f) (by push_cast; linear_combination (1-t)^2*e)
  exact ⟨⟨by positivity, by nlinarith, by push_cast; linear_combination (2*q*t+1+t^2)*e⟩, i, g r, j f,
    Int.cast_pos.1 (by nlinarith : (0:ℝ) < q)⟩

lemma I : a 4 < 0 ∧ ∃ t q, S t q ∧ residual 4 = -(2*t-t^2) := by
  have h : √44^2 = 44 := by simp
  have : 6.6332495 < √44 := by rw [Real.lt_sqrt] <;> norm_num
  have : √44 < 6.633249581 := by nlinarith
  have b := (M (x := √44-6) (2*√44-13) 2 (.inl rfl) (by ring)).1
  have c := (M (8*√44-53) 4 (.inl b) (by ring)).1
  have e := (M (-(796-120*√44)) 15 (.inl c) (by ring)).1
  obtain ⟨f, g⟩ := M (-(2*(199-30*√44)-(199-30*√44)^2)) 99 (.inr e) (by linear_combination -900*h)
  exact ⟨(g e).trans_lt (by decide), _, 199, ⟨by linarith, by linarith, by linear_combination -900*h⟩, f⟩

lemma P (k) : ∃ t q, S t q ∧ residual (2*k+4) = -(2*t-t^2) :=
  k.rec I.2 fun _ ⟨_,_,h,r⟩ => ⟨_, _, (K h r).1, (K h r).2.1⟩

end OMA.S_oeis_a228934

open OMA.S_oeis_a228934 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228934.main := by
  constructor <;> intro n hn
  · by_cases h : n = 4
    · exact h ▸ I.1
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+4+1 ∨ n = 2*k+4+1+1 := ⟨(n-5)/2, by omega⟩ <;>
    obtain ⟨_,_,h,r⟩ := P k <;> have := K h r <;> omega
  · obtain ⟨_,_,h,r⟩ := P (n-3)
    obtain ⟨h0,h3,h1,h2,-⟩ := K h r
    rw [show 2*n = 2*(n-3)+4+1+1 by omega, Nat.add_sub_cancel, h1, h2, (K h0 h3).2.2.1]
    ring_nf; simp
