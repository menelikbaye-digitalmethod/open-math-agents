import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace FiveFree

private theorem periodic {r p : ℕ} (h : p ≡ r [MOD 5]) (hfour : r ^ 4 ≡ 1 [MOD 5]) (e : ℕ) :
    p ^ e ≡ r ^ (e % 4) [MOD 5] := by
  refine (h.pow e).trans ?_
  calc
    r ^ e = r ^ (e % 4) * (r ^ 4) ^ (e / 4) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ r ^ (e % 4) * 1 ^ (e / 4) [MOD 5] := (hfour.pow _).mul_left _
    _ = _ := by simp

end FiveFree

open FiveFree in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _ hn hex p hp
  obtain ⟨hne, hpf⟩ := Finset.mem_erase.mp hp
  let e := n.factorization p
  have hodd : p ^ e % 2 = 1 :=
    Nat.odd_iff.mp (((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hne).pow)
  have hzero : p ^ e % 5 ≠ 0 := by
    intro hz
    exact hn (((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz)).trans
      (Nat.dvd_of_mem_primeFactors hpf))
  have hfour : p ^ e % 5 ≠ 4 := hex p hpf hne
  refine ⟨?_, ?_, ?_⟩
  · change p ^ e % 10 = 1 ∨ p ^ e % 10 = 3 ∨ p ^ e % 10 = 7
    omega
  · rintro (h | h) he
    · have hres := periodic (r := 2) (p := p) h (by decide) e
      exact hfour (by change p ^ e % 5 = 2 ^ (e%4) % 5 at hres; rwa [he] at hres)
    · have hres := periodic (r := 3) (p := p) h (by decide) e
      exact hfour (by change p ^ e % 5 = 3 ^ (e%4) % 5 at hres; rwa [he] at hres)
  · intro h
    change Even e
    by_contra he
    have hr : e % 4 = 1 ∨ e % 4 = 3 := by rw [Nat.even_iff] at he; omega
    have hres := periodic (r := 4) (p := p) h (by decide) e
    change p ^ e % 5 = 4 ^ (e%4) % 5 at hres
    rcases hr with hr | hr <;> rw [hr] at hres <;> exact hfour hres
