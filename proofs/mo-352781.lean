import OMAStatements.S_mo_352781
import Mathlib
open OMA.S_mo_352781
private theorem endpoint (a b : ℂ) (h : a * b = 1) (n : ℕ) : a ^ (n + 2) + b ^ (n + 2) = localCoeff a b (n + 2) - localCoeff a b n := by
  unfold localCoeff
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, pow_zero, mul_one, zero_add, one_mul, Nat.sub_zero]
  have he : (∑ j ∈ Finset.range (n + 1), a ^ (j + 1) * b ^ (n + 2 - (j + 1))) = ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh : n + 2 - (j + 1) = (n - j) + 1 := by omega
    rw [hh, pow_succ, pow_succ]
    calc
      a ^ j * a * (b ^ (n - j) * b) = a ^ j * b ^ (n - j) * (a * b) := by ring
      _ = _ := by rw [h, mul_one]
  rw [he]
  ring
private theorem roots (a b x y z : ℂ) (h : a * b = 1) (k : x * y = 1) :
    z ^ 2 - (a + b) * (x + y) * z + ((a + b) ^ 2 + (x + y) ^ 2 - 4) = 0 ↔ z = a * x + b * y ∨ z = a * y + b * x := by
  have hf : z ^ 2 - (a + b) * (x + y) * z + ((a + b) ^ 2 + (x + y) ^ 2 - 4) = (z - (a * x + b * y)) * (z - (a * y + b * x)) := by
    linear_combination -(a ^ 2 + b ^ 2 - 2) * k - (x ^ 2 + y ^ 2 - 2) * h
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]
private theorem same_mem (a b x y z : ℂ) : z ∈ sameValues a b x y ↔ z = a * x + b * y ∨ z = a * y + b * x := by
  change (∃ u v s t : ℂ, _) ↔ _
  constructor
  · rintro ⟨u,v,s,t, h,k,e⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl e
    · exact Or.inr e
    · exact Or.inr (by simpa [add_comm, mul_comm] using e)
    · exact Or.inl (by simpa [add_comm, mul_comm] using e)
  · rintro (rfl | rfl)
    · exact ⟨a,b,x,y,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨a,b,y,x,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,rfl⟩
private theorem tw (a b x y : ℂ) (r s : ℕ) : twistedValues a b x y r s = {a ^ r * y ^ s + x ^ r * b ^ s, b ^ r * y ^ s + x ^ r * a ^ s, a ^ r * x ^ s + y ^ r * b ^ s, b ^ r * x ^ s + y ^ r * a ^ s} := by
  ext z
  change (∃ u v w t : ℂ, _) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u,v,w,t,h,k,rfl⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨a,b,x,y,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨b,a,x,y,Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨a,b,y,x,Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,rfl⟩
    · exact ⟨b,a,y,x,Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_352781.main := by
  intro c p q _ _ _ a b x y hab hxy hp hq hm
  have one (u v : ℂ) : localCoeff u v 1 = u + v := by
    unfold localCoeff
    simp [Finset.sum_range_succ, add_comm]
  have hcp : c p = a + b := by simpa [one] using hp 1
  have hcq : c q = x + y := by simpa [one] using hq 1
  have hcpq : c (p * q) = (a + b) * (x + y) := by simpa [hcp, hcq] using hm 1 1
  refine ⟨fun n => ?_, fun n => ?_, ⟨hcp,hcq⟩, ?_, ?_, tw a b x y, ?_⟩
  · rw [hp, hp]; exact endpoint a b hab n
  · rw [hq, hq]; exact endpoint x y hxy n
  · ext z
    rw [same_mem]
    change _ ↔ z ^ 2 - c (p * q) * z + (c p ^ 2 + c q ^ 2 - 4) = 0
    rw [hcpq,hcp,hcq,roots a b x y z hab hxy]
  · have hh : a*x+b*y = a*y+b*x ↔ a=b ∨ x=y := by
      rw [← sub_eq_zero]
      have e : a*x+b*y-(a*y+b*x) = (a-b)*(x-y) := by ring
      rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [same_mem]
    constructor
    · intro h
      exact hh.mp (h _ (Or.inl rfl) _ (Or.inr rfl))
    · intro h z hz w hw
      have e := hh.mpr h
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | exact e | exact e.symm
  · intro r
    have h₁ : a ^ r * b ^ r = 1 := by rw [← mul_pow, hab, one_pow]
    have h₂ : x ^ r * y ^ r = 1 := by rw [← mul_pow, hxy, one_pow]
    ext z
    rw [tw]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change _ ↔ z ^ 2 - (a ^ r + b ^ r) * (x ^ r + y ^ r) * z + _ = 0
    rw [roots _ _ _ _ _ h₁ h₂]
    simp only [mul_comm (x ^ r) (b ^ r), mul_comm (x ^ r) (a ^ r), mul_comm (y ^ r) (b ^ r), mul_comm (y ^ r) (a ^ r)]
    rw [add_comm (b ^ r * x ^ r) (a ^ r * y ^ r), add_comm (b ^ r * y ^ r) (a ^ r * x ^ r)]
    tauto
