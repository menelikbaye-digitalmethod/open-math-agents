import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-! Exclude the odd multiples of 404 using two different suppliers of the simple prime 23. -/
namespace OMA.CurioSAI404.Pratt

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => if n=0 then [] else (n%2==1) :: digits k (n/2)

def expValue : List Bool → ℕ
  | [] => 0
  | b::bs => 2*expValue bs + (if b then 1 else 0)

def residue (p a : ℕ) : List Bool → ℕ
  | [] => 1%p
  | b::bs => let r := residue p a bs
             (r*r*(if b then a else 1))%p

theorem residue_cast (p a : ℕ) (bs : List Bool) :
    (residue p a bs : ZMod p) = (a : ZMod p) ^ expValue bs := by
  induction bs with
  | nil => simp [residue,expValue,ZMod.natCast_mod]
  | cons b bs ih =>
    cases b <;> simp [residue,expValue,ZMod.natCast_mod,ih,pow_add,pow_mul',pow_two]

def checkedPow (p g n : ℕ) (one : Bool) :=
  let bs := digits (n.log2 + 1) n
  let r := residue p g bs
  (expValue bs == n) && (r < p) && ((r == 1) == one)

private theorem checked_one {p g n : ℕ} (h : checkedPow p g n true = true) :
    (g : ZMod p)^n=1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨hn,_⟩,hr⟩ := h
  rw [←hn, ←residue_cast, hr]
  simp

private theorem checked_ne {p g n : ℕ} (hp : 1 < p) (h : checkedPow p g n false = true) :
    (g : ZMod p)^n≠1 := by
  unfold checkedPow at h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨hn,hb⟩,hr⟩ := h
  intro hh
  rw [← hn, ←residue_cast] at hh
  have he := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt hb, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at he
  exact hr he

def factorProduct (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun f => f.1^f.2)).prod

private theorem factor_present {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hf : ∀ f ∈ fs, f.1.Prime) (hd : q ∣ factorProduct fs) : ∃ f ∈ fs, q=f.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    change q ∣ f.1^f.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact ⟨f, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq (hf f List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow hd)⟩
    · obtain ⟨w,hw,he⟩ := ih (fun w hw => hf _ (List.mem_cons_of_mem _ hw)) hd
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩

def valid (p g : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && (factorProduct fs == p-1) && checkedPow p g (p-1) true &&
    fs.all (fun f => checkedPow p g ((p-1)/f.1) false)

theorem verify {p g : ℕ} {fs : List (ℕ × ℕ)} (hv : valid p g fs = true)
    (hf : ∀ f ∈ fs, f.1.Prime) : p.Prime := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hv
  obtain ⟨⟨⟨hp,hfac⟩,hs⟩,hn⟩ := hv
  refine lucas_primality p (g : ZMod p) (checked_one hs) ?_
  intro q hq hd
  obtain ⟨f,hf',rfl⟩ := factor_present hq hf (hfac ▸ hd)
  exact checked_ne hp (hn f hf')

end OMA.CurioSAI404.Pratt

namespace OMA.CurioSAI404

theorem prime_2 : Nat.Prime 2 := by decide +kernel

theorem prime_5 : Nat.Prime 5 := by decide +kernel

theorem prime_3 : Nat.Prime 3 := by decide +kernel

theorem prime_11 : Nat.Prime 11 := by decide +kernel

theorem prime_13 : Nat.Prime 13 := by decide +kernel

theorem prime_43 : Nat.Prime 43 := by decide +kernel

theorem prime_19 : Nat.Prime 19 := by decide +kernel

theorem prime_23 : Nat.Prime 23 := by decide +kernel

theorem prime_37 : Nat.Prime 37 := by decide +kernel

theorem prime_101 : Nat.Prime 101 := by decide +kernel

theorem prime_25301 : Nat.Prime 25301 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=3) (fs:=[(2,2),(5,2),(11,1),(23,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_11
  · exact prime_23

theorem prime_191 : Nat.Prime 191 := by decide +kernel

theorem prime_383 : Nat.Prime 383 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=5) (fs:=[(2,1),(191,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact prime_2
  · exact prime_191

theorem prime_109 : Nat.Prime 109 := by decide +kernel

theorem prime_31393 : Nat.Prime 31393 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=5) (fs:=[(2,5),(3,2),(109,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_109

theorem prime_103 : Nat.Prime 103 := by decide +kernel

theorem prime_7829 : Nat.Prime 7829 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=2) (fs:=[(2,2),(19,1),(103,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact prime_2
  · exact prime_19
  · exact prime_103

theorem prime_1831987 : Nat.Prime 1831987 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=3) (fs:=[(2,1),(3,2),(13,1),(7829,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_13
  · exact prime_7829

theorem prime_813402229 : Nat.Prime 813402229 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=6) (fs:=[(2,2),(3,1),(37,1),(1831987,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_37
  · exact prime_1831987

theorem prime_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=3) (fs:=[(2,1),(3,1),(43,1),(383,1),(31393,1),(813402229,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_3
  · exact prime_43
  · exact prime_383
  · exact prime_31393
  · exact prime_813402229

theorem prime_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  apply OMA.CurioSAI404.Pratt.verify (g:=3) (fs:=[(2,7),(5,1),(101,1),(25301,1),(2523228945996153559,1)]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact prime_2
  · exact prime_5
  · exact prime_101
  · exact prime_25301
  · exact prime_2523228945996153559

end OMA.CurioSAI404

namespace OMA.CurioSAI404
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
private theorem root_rules {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    ∃ S : Finset ℕ,
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → c∣2^(padicValNat 2 n)+1 → c∈S) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ r∈S,c∣p+1 → c∣r+1 → p=r) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → c∣1+3^(n.factorization 3) → c∈S) := by
  have h3n := ((hs 3).mpr rfl).2.2
  have h3:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans h3n,hn.2.ne'⟩
  have simple (p : ℕ) (hp : p∈n.primeFactors) (p2 : p≠2) (p3 : p≠3) : n.factorization p=1 := by
    have pr:=Nat.prime_of_mem_primeFactors hp
    have pos:=pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have no : ¬2≤n.factorization p := fun hh=>p3 ((hs p).mp ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hh⟩)
    omega
  obtain ⟨hp,hb⟩:=kernel_balance_one hn h3 (by decide) simple
  have hkernel (c : ℕ) (pr : c.Prime) (d : c∣3^n.factorization 3) : c∈({3} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))
  obtain ⟨next,seed,unique,_,_,_,oddSeed,_⟩:=facts hp hkernel hb
  refine ⟨_,fun c pr h2 h3=>next c pr h2 (by simpa using h3),?_,
    fun c pr h2 h3=>unique c pr h2 (by simpa using h3),fun c pr h2 h3=>oddSeed c pr h2 (by simpa using h3)⟩
  intro c pr h2 h3 d
  exact seed c pr h2 (by simpa using h3) (by simpa [Nat.factorization_def n Nat.prime_two] using d)

private theorem odd_index_factor {a d : ℕ} (ha : a%(2*d)=d) :
    2^d+1∣2^a+1 := by
  have k:=Nat.mod_add_div a (2*d)
  rw [ha] at k
  have he : a=d*(2*(a/(2*d))+1) := by calc a = d+(2*d)*(a/(2*d)) := k.symm
                                      _ = _ := by ring
  rw [he,pow_mul]
  simpa using (show Odd (2*(a/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1

end OMA.CurioSAI404

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0,?_⟩
  intro n hn hs he _ _ _ _ h404 _
  obtain ⟨S,_,seed,uniq,odd⟩:=OMA.CurioSAI404.root_rules hn hs
  let p : ℕ:=4126631533969610752526181761
  have pr : p.Prime := OMA.CurioSAI404.prime_4126631533969610752526181761
  have hp:=seed p pr (by decide) (by decide) ((by decide +kernel : p∣2^404+1).trans
    (OMA.CurioSAI404.odd_index_factor h404))
  have h2851:=odd 2851 (by norm_num) (by decide) (by decide) (by rw [he];decide)
  exact False.elim ((by decide : p≠2851) (uniq 23 (by decide) (by decide) (by decide)
    p hp 2851 h2851 (by decide) (by decide)))
