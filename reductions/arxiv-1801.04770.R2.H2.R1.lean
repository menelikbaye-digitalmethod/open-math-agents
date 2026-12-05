import OMAReductions.R_arxiv_1801_04770_R2

/-! Primitive odd points and normalized even points on the squarefree twists.
In the even case write d=2D and a=2A. The equation forces D ≡ 7 mod 8,
and takes the form D u² + 1 = 2^(e-1) A^e. -/
namespace OMA.R_arxiv_1801_04770_R2_H2_R1

def H1 : Prop :=
  ∀ d e a b u v : ℕ, Squarefree d → (e = 9 ∨ e = 15 ∨ e = 25) →
    2 < a → 2 < b → d % 2 = 1 →
    a % 8 = (d+2) % 8 → b % 8 = (d+2) % 8 →
    a.Coprime u → b.Coprime v →
    d*u^2 + 2 = a^e → d*v^2 + 2 = b^e → a = b

def H2 : Prop :=
  ∀ D e A B u v : ℕ, Squarefree D → D % 8 = 7 → (e = 9 ∨ e = 15 ∨ e = 25) →
    1 < A → 1 < B → u % 2 = 1 → v % 2 = 1 → A.Coprime u → B.Coprime v →
    D*u^2 + 1 = 2^(e-1)*A^e → D*v^2 + 1 = 2^(e-1)*B^e → A = B

private theorem residues (d a u e : ℕ) (he : e = 9 ∨ e = 15 ∨ e = 25)
    (h : d*u^2+2 = a^e) :
    u % 2 = 1 ∧ ((d%2 = 1 ∧ a%8 = (d+2)%8) ∨ (d%16 = 14 ∧ a%2 = 0)) := by
  have h16 : (d : ZMod 16)*(u : ZMod 16)^2+2 = (a : ZMod 16)^e := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun t : ℕ => (t : ZMod 16)) h
  have table : ∀ D U A : ZMod 16, ∀ E ∈ ([9,15,25] : List ℕ),
      D*U^2+2 = A^E → U.val%2 = 1 ∧
        ((D.val%2 = 1 ∧ A.val%8 = (D.val+2)%8) ∨ (D.val = 14 ∧ A.val%2 = 0)) := by decide +kernel
  have ht := table d u a e (by simpa using he) h16
  simp only [ZMod.val_natCast] at ht
  omega

private theorem primitive (d a u e : ℕ) (he : 0 < e) (hu : u%2 = 1)
    (h : d*u^2+2 = a^e) : a.Coprime u := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpu
  have hpow := hpa.trans (dvd_pow_self a he.ne')
  have hterm : p ∣ d*u^2 := dvd_mul_of_dvd_right (hpu.trans (dvd_pow_self u (by decide : 2 ≠ 0))) d
  rw [← h] at hpow
  have htwo := (Nat.dvd_add_right hterm).mp hpow
  have hp2 := (Nat.dvd_prime Nat.prime_two).mp htwo
  rcases hp2 with h1 | rfl
  · exact hp.ne_one h1
  · omega

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2.H2 := by
  intro oddCase evenCase d e a b u v hd he ha hb hA hB
  obtain ⟨hu, hda⟩ := residues d a u e he hA
  obtain ⟨hv, hdb⟩ := residues d b v e he hB
  have hac := primitive d a u e (by omega) hu hA
  have hbc := primitive d b v e (by omega) hv hB
  rcases hda with ⟨hd1,ha8⟩ | ⟨hd14,ha2⟩
  · rcases hdb with ⟨_,hb8⟩ | ⟨_,_⟩
    · exact oddCase d e a b u v hd he ha hb hd1 ha8 hb8 hac hbc hA hB
    · omega
  · obtain hb2 : b%2 = 0 := by rcases hdb with h | h <;> omega
    have halve (x w : ℕ) (hx : x%2 = 0) (hh : d*w^2+2 = x^e) :
        d/2*w^2+1 = 2^(e-1)*(x/2)^e := by
      have hx' : x = 2*(x/2) := by omega
      have hd' : d = 2*(d/2) := by omega
      conv_rhs at hh => rw [hx', mul_pow]
      rw [hd'] at hh
      have hp : (2:ℕ)^e = 2^(e-1)*2 := by
        conv_lhs => rw [show e = (e-1)+1 by omega, pow_succ]
      rw [hp] at hh
      nlinarith only [hh]
    have da : a/2 ∣ a := ⟨2,by omega⟩
    have db : b/2 ∣ b := ⟨2,by omega⟩
    have dd : d/2 ∣ d := ⟨2,by omega⟩
    have eq := evenCase (d/2) e (a/2) (b/2) u v (hd.squarefree_of_dvd dd)
      (by omega) he (by omega) (by omega) hu hv (hac.of_dvd_left da) (hbc.of_dvd_left db)
      (halve a u ha2 hA) (halve b v hb2 hB)
    omega

end OMA.R_arxiv_1801_04770_R2_H2_R1
