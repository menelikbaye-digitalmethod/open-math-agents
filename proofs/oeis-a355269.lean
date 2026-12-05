import OMAStatements.S_oeis_a355269

/-!
A refutation of the conjunction in OEIS A355269.
Authors of the source conjecture: David James Sycamore and Michael De Vlieger.
The recurrence, positivity, injectivity and coverage lemmas in Sequence355 adapt samyycX's
earlier public reduction, PR 112776. All numerical certificates below are checked
by the kernel from the arithmetic definitions.
-/

/- ReplayPrim -/
namespace A355269

structure State where
  oddRoot : Nat
  root : Nat
  normalFront : Nat
  normalBits : Nat
  thirdFront : Nat
  thirdBits : Nat
  deriving DecidableEq

def smallFactor (n : Nat) : Nat :=
  if n%2 = 0 then 2 else
  if n%3 = 0 then 3 else
  if n%5 = 0 then 5 else
  if n%7 = 0 then 7 else
  if n%11 = 0 then 11 else
  if n%13 = 0 then 13 else
  if Nat.gcd n 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d = 1 then n else (if Nat.gcd n 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad != 1 then (if Nat.gcd n 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 != 1 then (if Nat.gcd n 0x404b1388841c66fce98adf253f35b355 != 1 then (if Nat.gcd n 0xe3791ca76a32b9 != 1 then (if Nat.gcd n 0x65e88f != 1 then (if Nat.gcd n 0x143 != 1 then (if Nat.gcd n 0x11 != 1 then 17 else 19) else (if Nat.gcd n 0x17 != 1 then 23 else (if Nat.gcd n 0x1d != 1 then 29 else 31))) else (if Nat.gcd n 0xfecf != 1 then (if Nat.gcd n 0x25 != 1 then 37 else (if Nat.gcd n 0x29 != 1 then 41 else 43)) else (if Nat.gcd n 0x2f != 1 then 47 else (if Nat.gcd n 0x35 != 1 then 53 else 59)))) else (if Nat.gcd n 0x63bed507 != 1 then (if Nat.gcd n 0xff7 != 1 then (if Nat.gcd n 0x3d != 1 then 61 else 67) else (if Nat.gcd n 0x47 != 1 then 71 else (if Nat.gcd n 0x49 != 1 then 73 else 79))) else (if Nat.gcd n 0xaeefb != 1 then (if Nat.gcd n 0x53 != 1 then 83 else (if Nat.gcd n 0x59 != 1 then 89 else 97)) else (if Nat.gcd n 0x65 != 1 then 101 else (if Nat.gcd n 0x67 != 1 then 103 else 107))))) else (if Nat.gcd n 0x4f748b0ee77ed05306d1 != 1 then (if Nat.gcd n 0x689538671 != 1 then (if Nat.gcd n 0x301d != 1 then (if Nat.gcd n 0x6d != 1 then 109 else 113) else (if Nat.gcd n 0x7f != 1 then 127 else (if Nat.gcd n 0x83 != 1 then 131 else 137))) else (if Nat.gcd n 0x2fb841 != 1 then (if Nat.gcd n 0x8b != 1 then 139 else (if Nat.gcd n 0x95 != 1 then 149 else 151)) else (if Nat.gcd n 0x9d != 1 then 157 else (if Nat.gcd n 0xa3 != 1 then 163 else 167)))) else (if Nat.gcd n 0x2505159dd491 != 1 then (if Nat.gcd n 0x5586a3 != 1 then (if Nat.gcd n 0xad != 1 then 173 else (if Nat.gcd n 0xb3 != 1 then 179 else 181)) else (if Nat.gcd n 0xbf != 1 then 191 else (if Nat.gcd n 0xc1 != 1 then 193 else 197))) else (if Nat.gcd n 0x8ee05b != 1 then (if Nat.gcd n 0xc7 != 1 then 199 else (if Nat.gcd n 0xd3 != 1 then 211 else 223)) else (if Nat.gcd n 0xe3 != 1 then 227 else (if Nat.gcd n 0xe5 != 1 then 229 else 233)))))) else (if Nat.gcd n 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af != 1 then (if Nat.gcd n 0x17c4fc695247616a3f4e573 != 1 then (if Nat.gcd n 0xe384dd5e23 != 1 then (if Nat.gcd n 0xe0ff != 1 then (if Nat.gcd n 0xef != 1 then 239 else 241) else (if Nat.gcd n 0xfb != 1 then 251 else (if Nat.gcd n 0x101 != 1 then 257 else 263))) else (if Nat.gcd n 0x1341eff != 1 then (if Nat.gcd n 0x10d != 1 then 269 else (if Nat.gcd n 0x10f != 1 then 271 else 277)) else (if Nat.gcd n 0x119 != 1 then 281 else (if Nat.gcd n 0x11b != 1 then 283 else 293)))) else (if Nat.gcd n 0x2da147fe0d3 != 1 then (if Nat.gcd n 0x174f5 != 1 then (if Nat.gcd n 0x133 != 1 then 307 else 311) else (if Nat.gcd n 0x139 != 1 then 313 else (if Nat.gcd n 0x13d != 1 then 317 else 331))) else (if Nat.gcd n 0x26ebcbf != 1 then (if Nat.gcd n 0x151 != 1 then 337 else (if Nat.gcd n 0x15b != 1 then 347 else 349)) else (if Nat.gcd n 0x161 != 1 then 353 else (if Nat.gcd n 0x167 != 1 then 359 else 367))))) else (if Nat.gcd n 0x91df9acab83c34b6fdbbf061 != 1 then (if Nat.gcd n 0x79ad35eaf89 != 1 then (if Nat.gcd n 0x22837 != 1 then (if Nat.gcd n 0x175 != 1 then 373 else 379) else (if Nat.gcd n 0x17f != 1 then 383 else (if Nat.gcd n 0x185 != 1 then 389 else 397))) else (if Nat.gcd n 0x418949b != 1 then (if Nat.gcd n 0x191 != 1 then 401 else (if Nat.gcd n 0x199 != 1 then 409 else 419)) else (if Nat.gcd n 0x1a5 != 1 then 421 else (if Nat.gcd n 0x1af != 1 then 431 else 433)))) else (if Nat.gcd n 0x1e42a1927fce7f != 1 then (if Nat.gcd n 0x534666d != 1 then (if Nat.gcd n 0x1b7 != 1 then 439 else (if Nat.gcd n 0x1bb != 1 then 443 else 449)) else (if Nat.gcd n 0x1c9 != 1 then 457 else (if Nat.gcd n 0x1cd != 1 then 461 else 463))) else (if Nat.gcd n 0x67e44fb != 1 then (if Nat.gcd n 0x1d3 != 1 then 467 else (if Nat.gcd n 0x1df != 1 then 479 else 487)) else (if Nat.gcd n 0x1eb != 1 then 491 else (if Nat.gcd n 0x1f3 != 1 then 499 else 503))))))) else (if Nat.gcd n 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef != 1 then (if Nat.gcd n 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b != 1 then (if Nat.gcd n 0x11e07160deb2f40062420baf87 != 1 then (if Nat.gcd n 0x255420942871 != 1 then (if Nat.gcd n 0x40be5 != 1 then (if Nat.gcd n 0x1fd != 1 then 509 else 521) else (if Nat.gcd n 0x20b != 1 then 523 else (if Nat.gcd n 0x21d != 1 then 541 else 547))) else (if Nat.gcd n 0xaa2acff != 1 then (if Nat.gcd n 0x22d != 1 then 557 else (if Nat.gcd n 0x233 != 1 then 563 else 569)) else (if Nat.gcd n 0x23b != 1 then 571 else (if Nat.gcd n 0x241 != 1 then 577 else 587)))) else (if Nat.gcd n 0x483e9d684ad5 != 1 then (if Nat.gcd n 0x56b87 != 1 then (if Nat.gcd n 0x251 != 1 then 593 else 599) else (if Nat.gcd n 0x259 != 1 then 601 else (if Nat.gcd n 0x25f != 1 then 607 else 613))) else (if Nat.gcd n 0xe5d4485 != 1 then (if Nat.gcd n 0x269 != 1 then 617 else (if Nat.gcd n 0x26b != 1 then 619 else 631)) else (if Nat.gcd n 0x281 != 1 then 641 else (if Nat.gcd n 0x283 != 1 then 643 else 647))))) else (if Nat.gcd n 0xc8901778bf857346a67c98abb7 != 1 then (if Nat.gcd n 0x75dec461f00f != 1 then (if Nat.gcd n 0x690f7 != 1 then (if Nat.gcd n 0x28d != 1 then 653 else 659) else (if Nat.gcd n 0x295 != 1 then 661 else (if Nat.gcd n 0x2a1 != 1 then 673 else 677))) else (if Nat.gcd n 0x13b8340d != 1 then (if Nat.gcd n 0x2ab != 1 then 683 else (if Nat.gcd n 0x2b3 != 1 then 691 else 701)) else (if Nat.gcd n 0x2c5 != 1 then 709 else (if Nat.gcd n 0x2cf != 1 then 719 else 727)))) else (if Nat.gcd n 0x26a9c83b1da0183 != 1 then (if Nat.gcd n 0x17fd41e1 != 1 then (if Nat.gcd n 0x2dd != 1 then 733 else (if Nat.gcd n 0x2e3 != 1 then 739 else 743)) else (if Nat.gcd n 0x2ef != 1 then 751 else (if Nat.gcd n 0x2f5 != 1 then 757 else 761))) else (if Nat.gcd n 0x1be2655f != 1 then (if Nat.gcd n 0x301 != 1 then 769 else (if Nat.gcd n 0x305 != 1 then 773 else 787)) else (if Nat.gcd n 0x31d != 1 then 797 else (if Nat.gcd n 0x329 != 1 then 809 else 811)))))) else (if Nat.gcd n 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b != 1 then (if Nat.gcd n 0x805f914875686d3aa08ead1974f != 1 then (if Nat.gcd n 0x1617af25e97db != 1 then (if Nat.gcd n 0xa4f63 != 1 then (if Nat.gcd n 0x335 != 1 then 821 else 823) else (if Nat.gcd n 0x33b != 1 then 827 else (if Nat.gcd n 0x33d != 1 then 829 else 839))) else (if Nat.gcd n 0x256db61f != 1 then (if Nat.gcd n 0x355 != 1 then 853 else (if Nat.gcd n 0x359 != 1 then 857 else 859)) else (if Nat.gcd n 0x35f != 1 then 863 else (if Nat.gcd n 0x36d != 1 then 877 else 881)))) else (if Nat.gcd n 0x7aaea27de49124f != 1 then (if Nat.gcd n 0x2a578f87 != 1 then (if Nat.gcd n 0x373 != 1 then 883 else (if Nat.gcd n 0x377 != 1 then 887 else 907)) else (if Nat.gcd n 0x38f != 1 then 911 else (if Nat.gcd n 0x397 != 1 then 919 else 929))) else (if Nat.gcd n 0x31c4e00f != 1 then (if Nat.gcd n 0x3a9 != 1 then 937 else (if Nat.gcd n 0x3ad != 1 then 941 else 947)) else (if Nat.gcd n 0x3b9 != 1 then 953 else (if Nat.gcd n 0x3c7 != 1 then 967 else 971))))) else (if Nat.gcd n 0x370d4a30dc7c6a96bdf65cae84ef != 1 then (if Nat.gcd n 0x366c79245c90d != 1 then (if Nat.gcd n 0xea787 != 1 then (if Nat.gcd n 0x3d1 != 1 then 977 else 983) else (if Nat.gcd n 0x3df != 1 then 991 else (if Nat.gcd n 0x3e5 != 1 then 997 else 1009))) else (if Nat.gcd n 0x3ed19b5b != 1 then (if Nat.gcd n 0x3f5 != 1 then 1013 else (if Nat.gcd n 0x3fb != 1 then 1019 else 1021)) else (if Nat.gcd n 0x407 != 1 then 1031 else (if Nat.gcd n 0x409 != 1 then 1033 else 1039)))) else (if Nat.gcd n 0x140d45bb525c35eb != 1 then (if Nat.gcd n 0x45b8fd8f != 1 then (if Nat.gcd n 0x419 != 1 then 1049 else (if Nat.gcd n 0x41b != 1 then 1051 else 1061)) else (if Nat.gcd n 0x427 != 1 then 1063 else (if Nat.gcd n 0x42d != 1 then 1069 else 1087))) else (if Nat.gcd n 0x4df88247 != 1 then (if Nat.gcd n 0x443 != 1 then 1091 else (if Nat.gcd n 0x445 != 1 then 1093 else 1097)) else (if Nat.gcd n 0x44f != 1 then 1103 else (if Nat.gcd n 0x455 != 1 then 1109 else 1117))))))))

def strip : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0,0)
  | fuel+1, n, p, v =>
    if n % p = 0 then strip fuel (n/p) p (v+1) else (n,v)

def factorGcd : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then 3*acc else
    let w := strip 24 (n/p) p 1
    factorGcd fuel w.1 (acc*(2*w.2+1))

def firstAvailable (normal : Bool) (d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, front, bits =>
    let z := if normal then (3*front-1)/2 else 3*front
    if bits % 2 = 0 && Nat.gcd d z == 1 then z
    else firstAvailable normal d fuel (front+1) (bits/2)

def insertFront (front bits newValue : Nat) : Nat × Nat :=
  let marked := bits ||| (1 <<< (newValue-front))
  let shift := Nat.log2 (marked ^^^ (marked+1))
  (front+shift, marked >>> shift)

def step (s : State) : Option State := do
  let d := factorGcd 24 s.root 1
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
  let z ← if d%3=0 then some normal else do
    let third := firstAvailable false d 600 s.thirdFront s.thirdBits
    if third=0 then none else some (min normal third)
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

def run : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match step s with
    | none => none
    | some t => run k t

end A355269

/- Weights -/
namespace A355269

def factorWeight (weight : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, acc =>
    if n=1 then acc else
    let p := smallFactor n
    if p=n then (weight+1)*acc else
    let w := strip 24 (n/p) p 1
    factorWeight weight fuel w.1 (acc*(weight*w.2+1))

theorem factorGcd_eq (k n acc : Nat) :
    factorGcd k n acc = factorWeight 2 k n acc := by
  induction k generalizing n acc with
  | zero => rfl
  | succ k ih => simp [factorGcd,factorWeight,ih]

end A355269

/- TreeBase -/
namespace A355269

inductive FactorTree
  | leaf (p : Nat)
  | pair (v : Nat) (left right : FactorTree)

def FactorTree.den : FactorTree → Nat
  | .leaf p | .pair p .. => p

def FactorTree.valid : FactorTree → Bool
  | .leaf p => decide (Nat.Prime p)
  | .pair v l r => (v == l.den*r.den) && l.valid && r.valid

def FactorTree.pick (t : FactorTree) (n : Nat) : Nat :=
  match t with
  | .leaf p => p
  | .pair _ l r => if Nat.gcd n l.den != 1 then l.pick n else r.pick n

theorem FactorTree.pick_spec (t : FactorTree) (n : Nat) (hv : t.valid = true)
    (h : ¬n.Coprime t.den) : (t.pick n).Prime ∧ t.pick n ∣ n := by
  induction t with
  | leaf p =>
    have hp : p.Prime := of_decide_eq_true hv
    exact ⟨hp, by by_contra hd; exact h (hp.coprime_iff_not_dvd.mpr hd).symm⟩
  | pair v l r il ir =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    change ¬n.Coprime v at h
    rw [hv.1.1,Nat.coprime_mul_iff_right] at h
    simp only [pick]
    split
    next hn => exact il hv.1.2 (by simpa [Nat.coprime_iff_gcd_eq_one] using hn)
    next hn => exact ir hv.2 (fun hc => h ⟨by simpa [Nat.coprime_iff_gcd_eq_one] using hn,hc⟩)

end A355269

/- PrimeTreeData -/
namespace A355269
def trialTree : FactorTree := (.pair 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d (.pair 0x6ab773d4e0c91d61fb5e923003e83afd08e7abe32f0bcc2d1847a55ace27cb9c9e3c253dfabf0d401773b129199dae951a788b2474e9374afc9c9dfa724a581a76e24d1dfe21a5654e4bd477f3fc64a5804fe7d2ad (.pair 0x129a58002b8ff52dc25b7cd17be3dbfa268fb63f10e89a2cc06ae0df2d5b15a80df3919d141 (.pair 0x404b1388841c66fce98adf253f35b355 (.pair 0xe3791ca76a32b9 (.pair 0x65e88f (.pair 0x143 (.leaf 17) (.leaf 19)) (.pair 0x50c5 (.leaf 23) (.pair 0x383 (.leaf 29) (.leaf 31)))) (.pair 0x23b6d0437 (.pair 0xfecf (.leaf 37) (.pair 0x6e3 (.leaf 41) (.leaf 43))) (.pair 0x23e19 (.leaf 47) (.pair 0xc37 (.leaf 53) (.leaf 59))))) (.pair 0x485b2c5de43e46e77d (.pair 0x63bed507 (.pair 0xff7 (.leaf 61) (.leaf 67)) (.pair 0x63f71 (.leaf 71) (.pair 0x1687 (.leaf 73) (.leaf 79)))) (.pair 0xb9b457e25b (.pair 0xaeefb (.leaf 83) (.pair 0x21b9 (.leaf 89) (.leaf 97))) (.pair 0x10fc21 (.leaf 101) (.pair 0x2b0d (.leaf 103) (.leaf 107)))))) (.pair 0x4a127bbc30ccd7c93308e020c1950bad110ef61be3d (.pair 0x4f748b0ee77ed05306d1 (.pair 0x689538671 (.pair 0x301d (.leaf 109) (.leaf 113)) (.pair 0x22c765 (.leaf 127) (.pair 0x461b (.leaf 131) (.leaf 137)))) (.pair 0xc27df857661 (.pair 0x2fb841 (.leaf 139) (.pair 0x57e3 (.leaf 149) (.leaf 151))) (.pair 0x413621 (.leaf 157) (.pair 0x6a55 (.leaf 163) (.leaf 167))))) (.pair 0xeea7f978100656605e2b3ad (.pair 0x2505159dd491 (.pair 0x5586a3 (.leaf 173) (.pair 0x7e8f (.leaf 179) (.leaf 181))) (.pair 0x6ecf3b (.leaf 191) (.pair 0x9485 (.leaf 193) (.leaf 197)))) (.pair 0x6725b4e64b5d (.pair 0x8ee05b (.leaf 199) (.pair 0xb7cd (.leaf 211) (.leaf 223))) (.pair 0xb8d0a7 (.leaf 227) (.pair 0xd06d (.leaf 229) (.leaf 233))))))) (.pair 0x5bc8ef210534f0333af65d67e30379b977d0929719bf4754265054647877b8356bd19434d66e3575554369f0c5413a6d (.pair 0x1c91ec2f4c26215fd0a799722aa01ec1416e67159ed9af (.pair 0x17c4fc695247616a3f4e573 (.pair 0xe384dd5e23 (.pair 0xe0ff (.leaf 239) (.leaf 241)) (.pair 0x102dedd (.leaf 251) (.pair 0x10807 (.leaf 257) (.leaf 263)))) (.pair 0x1abeb5831c871 (.pair 0x1341eff (.leaf 269) (.pair 0x1253b (.leaf 271) (.leaf 277))) (.pair 0x163888f (.leaf 281) (.pair 0x143e7 (.leaf 283) (.leaf 293))))) (.pair 0x133b3c9f5f921d0507000bd5 (.pair 0x2da147fe0d3 (.pair 0x174f5 (.leaf 307) (.leaf 311)) (.pair 0x1f521a7 (.leaf 313) (.pair 0x199df (.leaf 317) (.leaf 331)))) (.pair 0x6be50caf337b7 (.pair 0x26ebcbf (.leaf 337) (.pair 0x1d90f (.leaf 347) (.leaf 349))) (.pair 0x2c5ab09 (.leaf 353) (.pair 0x202a9 (.leaf 359) (.leaf 367)))))) (.pair 0x3366efb5eeaf4a726f7f3e8d533f82c4f01179211ab55f560a3 (.pair 0x91df9acab83c34b6fdbbf061 (.pair 0x79ad35eaf89 (.pair 0x22837 (.leaf 373) (.leaf 379)) (.pair 0x386863f (.leaf 383) (.pair 0x25b41 (.leaf 389) (.leaf 397)))) (.pair 0x132e89e9376c19 (.pair 0x418949b (.leaf 401) (.pair 0x29d6b (.leaf 409) (.leaf 419))) (.pair 0x4aedb5b (.leaf 421) (.pair 0x2d8ff (.leaf 431) (.leaf 433))))) (.pair 0x5a353827d7e49aa3c7f5011bf83 (.pair 0x1e42a1927fce7f (.pair 0x534666d (.leaf 439) (.pair 0x308fb (.leaf 443) (.leaf 449))) (.pair 0x5d0651b (.leaf 457) (.pair 0x341c3 (.leaf 461) (.leaf 463)))) (.pair 0x2fb272597f54fd (.pair 0x67e44fb (.leaf 467) (.pair 0x38f39 (.leaf 479) (.leaf 487))) (.pair 0x7587c67 (.leaf 491) (.pair 0x3d475 (.leaf 499) (.leaf 503)))))))) (.pair 0x1e1b4cac263760e279761f88bfdd9093e3620e7921f6c95019ef1d0864c0937f95fbaa1c0c585c13834bae00be5b9ca3b1c9f7ff59f27528adf0eea2db2c1a9a2bfb67291385460946a0e4ca0231681ce9617ae2614ea3c72c39fcb6d0e9bc721a19bcde58ec3c89b82b2f688b81 (.pair 0x1ceb05e4c26f8160ef14b724fde399d50a155ade121838527e585f8e38a10c7ca7753ea21e39998a8484f3372b056c4b863096f5ef (.pair 0x47fd7018f9ee2b7301cdcc659b333ddd5dd68df49a247efa10b (.pair 0x11e07160deb2f40062420baf87 (.pair 0x255420942871 (.pair 0x40be5 (.leaf 509) (.leaf 521)) (.pair 0x939999d (.leaf 523) (.pair 0x483f7 (.leaf 541) (.leaf 547)))) (.pair 0x7a994883349377 (.pair 0xaa2acff (.leaf 557) (.pair 0x4e35b (.leaf 563) (.leaf 569))) (.pair 0xb870189 (.leaf 571) (.pair 0x52b0b (.leaf 577) (.leaf 587))))) (.pair 0x406eaf02d7b8127a6cc98d7b5d (.pair 0x483e9d684ad5 (.pair 0x56b87 (.leaf 593) (.leaf 599)) (.pair 0xd5445c3 (.leaf 601) (.pair 0x5ad7b (.leaf 607) (.leaf 613)))) (.pair 0xe451352ebca269 (.pair 0xe5d4485 (.leaf 617) (.pair 0x5f5bd (.leaf 619) (.leaf 631))) (.pair 0xfe50d95 (.leaf 641) (.pair 0x65915 (.leaf 643) (.leaf 647)))))) (.pair 0x66d584dbfa932d0acc7c2a9235d025e0911769c9829f80eae5d552d (.pair 0xc8901778bf857346a67c98abb7 (.pair 0x75dec461f00f (.pair 0x690f7 (.leaf 653) (.leaf 659)) (.pair 0x11f36ba9 (.leaf 661) (.pair 0x6f3c5 (.leaf 673) (.leaf 677)))) (.pair 0x1b399405df9e1d9 (.pair 0x13b8340d (.leaf 683) (.pair 0x76427 (.leaf 691) (.leaf 701))) (.pair 0x1616f5fd (.leaf 709) (.pair 0x7f9d9 (.leaf 719) (.leaf 727))))) (.pair 0x8342192519f04a2da69675c044e3b (.pair 0x26a9c83b1da0183 (.pair 0x17fd41e1 (.leaf 733) (.pair 0x860d5 (.leaf 739) (.leaf 743))) (.pair 0x19c977e3 (.leaf 751) (.pair 0x8ca4d (.leaf 757) (.leaf 761)))) (.pair 0x36518f1ed35fae9 (.pair 0x1be2655f (.leaf 769) (.pair 0x9485f (.leaf 773) (.leaf 787))) (.pair 0x1f2afcb7 (.leaf 797) (.pair 0xa02e3 (.leaf 809) (.leaf 811))))))) (.pair 0x10a85a34d72271600d2e66862f14f42697f4569d1e66463d607df4ac3c34477f3f8371b586a24bb637c95b6bd7df423f7560e566bdb07b0858f (.pair 0x27de70581d76c11a6805839ff571556d355468293cba55421bf70f14b (.pair 0x805f914875686d3aa08ead1974f (.pair 0x1617af25e97db (.pair 0xa4f63 (.leaf 821) (.leaf 823)) (.pair 0x2248eb29 (.leaf 827) (.pair 0xa9ceb (.leaf 829) (.leaf 839)))) (.pair 0x5cf8b00af78429d (.pair 0x256db61f (.leaf 853) (.pair 0xb3ba3 (.leaf 857) (.leaf 859))) (.pair 0x27be57c3 (.leaf 863) (.pair 0xbca1d (.leaf 877) (.leaf 881))))) (.pair 0x4f8184524c2c10e41143a135300745 (.pair 0x7aaea27de49124f (.pair 0x2a578f87 (.leaf 883) (.pair 0xc469d (.leaf 887) (.leaf 907))) (.pair 0x2e5bc8f9 (.leaf 911) (.pair 0xd06f7 (.leaf 919) (.leaf 929)))) (.pair 0xa5e789be0bdcc2b (.pair 0x31c4e00f (.leaf 937) (.pair 0xd98f7 (.leaf 941) (.leaf 947))) (.pair 0x3555f625 (.leaf 953) (.pair 0xe53cd (.leaf 967) (.leaf 971)))))) (.pair 0x6af598df3aaa225a0f938180585901efd95add728543ffde043042964d (.pair 0x370d4a30dc7c6a96bdf65cae84ef (.pair 0x366c79245c90d (.pair 0xea787 (.leaf 977) (.leaf 983)) (.pair 0x3b6bc7cb (.leaf 991) (.pair 0xf5995 (.leaf 997) (.leaf 1009)))) (.pair 0x102f4743ff914eeb (.pair 0x3ed19b5b (.leaf 1013) (.pair 0xfe00f (.leaf 1019) (.leaf 1021))) (.pair 0x41f4bfb1 (.leaf 1031) (.pair 0x106087 (.leaf 1033) (.leaf 1039))))) (.pair 0x1f160b4ad00a9581484379d9bf47083 (.pair 0x140d45bb525c35eb (.pair 0x45b8fd8f (.leaf 1049) (.pair 0x1103e7 (.leaf 1051) (.leaf 1061))) (.pair 0x499fcbe5 (.leaf 1063) (.pair 0x11bb13 (.leaf 1069) (.leaf 1087)))) (.pair 0x18cdf977900c91c9 (.pair 0x4df88247 (.leaf 1091) (.pair 0x124bad (.leaf 1093) (.leaf 1097))) (.pair 0x5170c36f (.leaf 1103) (.pair 0x12e6e1 (.leaf 1109) (.leaf 1117)))))))))
private theorem good_leaf {p : Nat} (h : p.Prime) : (FactorTree.leaf p).valid=true :=
  decide_eq_true h
private theorem good_pair {p : Nat} {l r : FactorTree} (hp : p=l.den*r.den)
    (hl : l.valid=true) (hr : r.valid=true) : (FactorTree.pair p l r).valid=true := by simp [FactorTree.valid,hp,hl,hr]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trialTree_valid : trialTree.valid = true :=
  (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 17) (by norm_num)) (good_leaf (p := 19) (by norm_num))) (good_pair rfl (good_leaf (p := 23) (by norm_num)) (good_pair rfl (good_leaf (p := 29) (by norm_num)) (good_leaf (p := 31) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 37) (by norm_num)) (good_pair rfl (good_leaf (p := 41) (by norm_num)) (good_leaf (p := 43) (by norm_num)))) (good_pair rfl (good_leaf (p := 47) (by norm_num)) (good_pair rfl (good_leaf (p := 53) (by norm_num)) (good_leaf (p := 59) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 61) (by norm_num)) (good_leaf (p := 67) (by norm_num))) (good_pair rfl (good_leaf (p := 71) (by norm_num)) (good_pair rfl (good_leaf (p := 73) (by norm_num)) (good_leaf (p := 79) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 83) (by norm_num)) (good_pair rfl (good_leaf (p := 89) (by norm_num)) (good_leaf (p := 97) (by norm_num)))) (good_pair rfl (good_leaf (p := 101) (by norm_num)) (good_pair rfl (good_leaf (p := 103) (by norm_num)) (good_leaf (p := 107) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 109) (by norm_num)) (good_leaf (p := 113) (by norm_num))) (good_pair rfl (good_leaf (p := 127) (by norm_num)) (good_pair rfl (good_leaf (p := 131) (by norm_num)) (good_leaf (p := 137) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 139) (by norm_num)) (good_pair rfl (good_leaf (p := 149) (by norm_num)) (good_leaf (p := 151) (by norm_num)))) (good_pair rfl (good_leaf (p := 157) (by norm_num)) (good_pair rfl (good_leaf (p := 163) (by norm_num)) (good_leaf (p := 167) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 173) (by norm_num)) (good_pair rfl (good_leaf (p := 179) (by norm_num)) (good_leaf (p := 181) (by norm_num)))) (good_pair rfl (good_leaf (p := 191) (by norm_num)) (good_pair rfl (good_leaf (p := 193) (by norm_num)) (good_leaf (p := 197) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 199) (by norm_num)) (good_pair rfl (good_leaf (p := 211) (by norm_num)) (good_leaf (p := 223) (by norm_num)))) (good_pair rfl (good_leaf (p := 227) (by norm_num)) (good_pair rfl (good_leaf (p := 229) (by norm_num)) (good_leaf (p := 233) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 239) (by norm_num)) (good_leaf (p := 241) (by norm_num))) (good_pair rfl (good_leaf (p := 251) (by norm_num)) (good_pair rfl (good_leaf (p := 257) (by norm_num)) (good_leaf (p := 263) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 269) (by norm_num)) (good_pair rfl (good_leaf (p := 271) (by norm_num)) (good_leaf (p := 277) (by norm_num)))) (good_pair rfl (good_leaf (p := 281) (by norm_num)) (good_pair rfl (good_leaf (p := 283) (by norm_num)) (good_leaf (p := 293) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 307) (by norm_num)) (good_leaf (p := 311) (by norm_num))) (good_pair rfl (good_leaf (p := 313) (by norm_num)) (good_pair rfl (good_leaf (p := 317) (by norm_num)) (good_leaf (p := 331) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 337) (by norm_num)) (good_pair rfl (good_leaf (p := 347) (by norm_num)) (good_leaf (p := 349) (by norm_num)))) (good_pair rfl (good_leaf (p := 353) (by norm_num)) (good_pair rfl (good_leaf (p := 359) (by norm_num)) (good_leaf (p := 367) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 373) (by norm_num)) (good_leaf (p := 379) (by norm_num))) (good_pair rfl (good_leaf (p := 383) (by norm_num)) (good_pair rfl (good_leaf (p := 389) (by norm_num)) (good_leaf (p := 397) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 401) (by norm_num)) (good_pair rfl (good_leaf (p := 409) (by norm_num)) (good_leaf (p := 419) (by norm_num)))) (good_pair rfl (good_leaf (p := 421) (by norm_num)) (good_pair rfl (good_leaf (p := 431) (by norm_num)) (good_leaf (p := 433) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 439) (by norm_num)) (good_pair rfl (good_leaf (p := 443) (by norm_num)) (good_leaf (p := 449) (by norm_num)))) (good_pair rfl (good_leaf (p := 457) (by norm_num)) (good_pair rfl (good_leaf (p := 461) (by norm_num)) (good_leaf (p := 463) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 467) (by norm_num)) (good_pair rfl (good_leaf (p := 479) (by norm_num)) (good_leaf (p := 487) (by norm_num)))) (good_pair rfl (good_leaf (p := 491) (by norm_num)) (good_pair rfl (good_leaf (p := 499) (by norm_num)) (good_leaf (p := 503) (by norm_num))))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 509) (by norm_num)) (good_leaf (p := 521) (by norm_num))) (good_pair rfl (good_leaf (p := 523) (by norm_num)) (good_pair rfl (good_leaf (p := 541) (by norm_num)) (good_leaf (p := 547) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 557) (by norm_num)) (good_pair rfl (good_leaf (p := 563) (by norm_num)) (good_leaf (p := 569) (by norm_num)))) (good_pair rfl (good_leaf (p := 571) (by norm_num)) (good_pair rfl (good_leaf (p := 577) (by norm_num)) (good_leaf (p := 587) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 593) (by norm_num)) (good_leaf (p := 599) (by norm_num))) (good_pair rfl (good_leaf (p := 601) (by norm_num)) (good_pair rfl (good_leaf (p := 607) (by norm_num)) (good_leaf (p := 613) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 617) (by norm_num)) (good_pair rfl (good_leaf (p := 619) (by norm_num)) (good_leaf (p := 631) (by norm_num)))) (good_pair rfl (good_leaf (p := 641) (by norm_num)) (good_pair rfl (good_leaf (p := 643) (by norm_num)) (good_leaf (p := 647) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 653) (by norm_num)) (good_leaf (p := 659) (by norm_num))) (good_pair rfl (good_leaf (p := 661) (by norm_num)) (good_pair rfl (good_leaf (p := 673) (by norm_num)) (good_leaf (p := 677) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 683) (by norm_num)) (good_pair rfl (good_leaf (p := 691) (by norm_num)) (good_leaf (p := 701) (by norm_num)))) (good_pair rfl (good_leaf (p := 709) (by norm_num)) (good_pair rfl (good_leaf (p := 719) (by norm_num)) (good_leaf (p := 727) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 733) (by norm_num)) (good_pair rfl (good_leaf (p := 739) (by norm_num)) (good_leaf (p := 743) (by norm_num)))) (good_pair rfl (good_leaf (p := 751) (by norm_num)) (good_pair rfl (good_leaf (p := 757) (by norm_num)) (good_leaf (p := 761) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 769) (by norm_num)) (good_pair rfl (good_leaf (p := 773) (by norm_num)) (good_leaf (p := 787) (by norm_num)))) (good_pair rfl (good_leaf (p := 797) (by norm_num)) (good_pair rfl (good_leaf (p := 809) (by norm_num)) (good_leaf (p := 811) (by norm_num)))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 821) (by norm_num)) (good_leaf (p := 823) (by norm_num))) (good_pair rfl (good_leaf (p := 827) (by norm_num)) (good_pair rfl (good_leaf (p := 829) (by norm_num)) (good_leaf (p := 839) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 853) (by norm_num)) (good_pair rfl (good_leaf (p := 857) (by norm_num)) (good_leaf (p := 859) (by norm_num)))) (good_pair rfl (good_leaf (p := 863) (by norm_num)) (good_pair rfl (good_leaf (p := 877) (by norm_num)) (good_leaf (p := 881) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 883) (by norm_num)) (good_pair rfl (good_leaf (p := 887) (by norm_num)) (good_leaf (p := 907) (by norm_num)))) (good_pair rfl (good_leaf (p := 911) (by norm_num)) (good_pair rfl (good_leaf (p := 919) (by norm_num)) (good_leaf (p := 929) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 937) (by norm_num)) (good_pair rfl (good_leaf (p := 941) (by norm_num)) (good_leaf (p := 947) (by norm_num)))) (good_pair rfl (good_leaf (p := 953) (by norm_num)) (good_pair rfl (good_leaf (p := 967) (by norm_num)) (good_leaf (p := 971) (by norm_num))))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 977) (by norm_num)) (good_leaf (p := 983) (by norm_num))) (good_pair rfl (good_leaf (p := 991) (by norm_num)) (good_pair rfl (good_leaf (p := 997) (by norm_num)) (good_leaf (p := 1009) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1013) (by norm_num)) (good_pair rfl (good_leaf (p := 1019) (by norm_num)) (good_leaf (p := 1021) (by norm_num)))) (good_pair rfl (good_leaf (p := 1031) (by norm_num)) (good_pair rfl (good_leaf (p := 1033) (by norm_num)) (good_leaf (p := 1039) (by norm_num)))))) (good_pair rfl (good_pair rfl (good_pair rfl (good_leaf (p := 1049) (by norm_num)) (good_pair rfl (good_leaf (p := 1051) (by norm_num)) (good_leaf (p := 1061) (by norm_num)))) (good_pair rfl (good_leaf (p := 1063) (by norm_num)) (good_pair rfl (good_leaf (p := 1069) (by norm_num)) (good_leaf (p := 1087) (by norm_num))))) (good_pair rfl (good_pair rfl (good_leaf (p := 1091) (by norm_num)) (good_pair rfl (good_leaf (p := 1093) (by norm_num)) (good_leaf (p := 1097) (by norm_num)))) (good_pair rfl (good_leaf (p := 1103) (by norm_num)) (good_pair rfl (good_leaf (p := 1109) (by norm_num)) (good_leaf (p := 1117) (by norm_num))))))))))
def trialDen : Nat := 0xc8ce0e2635e9d6900c39bcff53a0b91a49f291aa80f6e276bddb0e9e84277e3f5af3ffe908f95f81ecf4d75019af36058a322268537db84700c666d64c51cb8df0335fe411bd2db770ad80464a5f9a703b1ee62490686cf7f2a2f331f35d61f4ccdc0188a123654a4bddd01d72689d36117cc1846393f319918e57655e61b7f476de9aff5385911db0884bff292f10092af1afa8b80c74ae9ea8b128ed3e8378ac4c607d3b3594a0c4a37bf14e091f07c5f255968e867920fbd2af551d1f57c7d182d
theorem trialTree_den : trialTree.den = trialDen := rfl
theorem smallFactor_eq (n : Nat) : smallFactor n = if n%2 = 0 then 2 else if n%3 = 0 then 3 else if n%5 = 0 then 5 else if n%7 = 0 then 7 else if n%11 = 0 then 11 else if n%13 = 0 then 13 else if Nat.gcd n trialDen = 1 then n else trialTree.pick n := by rfl

end A355269

/- PrimeCover -/
namespace A355269

private def covered (q : Nat) : Bool :=
  q ≤ 1 || q == 2 || q == 3 || q == 5 || q == 7 || q == 11 || q == 13 ||
    trialDen % q == 0 ||
    (List.range 35).any (fun k => 2 ≤ k && k < q && q%k == 0)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem all_covered : (List.range 1122).all covered = true := by decide +kernel

theorem trial_covers : ∀ q ∈ Finset.range 1122,
    q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 11 → q ≠ 13 → q ∣ trialDen := by
  intro q hq hp h2 h3 h5 h7 h11 h13
  have h := List.all_eq_true.mp all_covered q (List.mem_range.mpr (Finset.mem_range.mp hq))
  by_contra hn
  have hnd : trialDen%q ≠ 0 := fun hh => hn (Nat.dvd_of_mod_eq_zero hh)
  simp [covered,show ¬q≤1 from not_le.mpr hp.one_lt,h2,h3,h5,h7,h11,h13,hnd] at h
  obtain ⟨k,_,⟨h1,hk⟩,hdiv⟩ := h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hdiv) with e | e <;> omega
end A355269

/- PrimeSound -/
namespace A355269
theorem smallFactor_spec (n : Nat) (hl : 1 < n) (hb : n ≤ 1255520) :
    (smallFactor n).Prime ∧ smallFactor n ∣ n := by
  rw [smallFactor_eq]
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h2
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h3
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h5
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h7
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h11
  split
  next h => exact ⟨by decide, Nat.dvd_of_mod_eq_zero h⟩
  rename_i h13
  split
  next hg =>
    refine ⟨?_,dvd_refl n⟩
    by_contra np
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hn : q ∣ n := Nat.minFac_dvd n
    have bound := Nat.minFac_sq_le_self (by omega : 0 < n) np
    change q ^ 2 ≤ n at bound
    have qle : q < 1122 := by
      by_contra! hn
      have hsq := Nat.pow_le_pow_left hn 2
      omega
    have modq := Nat.mod_eq_zero_of_dvd hn
    have hd : q ∣ trialDen := trial_covers q (Finset.mem_range.mpr qle) hq
      (fun eq => h2 (eq ▸ modq)) (fun eq => h3 (eq ▸ modq))
      (fun eq => h5 (eq ▸ modq)) (fun eq => h7 (eq ▸ modq))
      (fun eq => h11 (eq ▸ modq)) (fun eq => h13 (eq ▸ modq))
    have hd1 := Nat.dvd_gcd hn hd
    rw [hg] at hd1
    have := Nat.dvd_one.mp hd1
    exact hq.ne_one this
  next hg =>
    apply FactorTree.pick_spec trialTree n trialTree_valid
    simpa [Nat.coprime_iff_gcd_eq_one, trialTree_den] using hg
end A355269

/- CountGeneric -/
namespace A355269

private theorem strip_sound {n p v k x w : Nat} (_hp : 1 < p)
    (he : strip k n p v = (x,w)) (hx : x ≠ 0) :
    n*p^v = x*p^w ∧ ¬p ∣ x ∧ x ≤ n := by
  induction k generalizing n v with
  | zero =>
    have bad : 0=x := congrArg Prod.fst he
    exact False.elim (hx bad.symm)
  | succ k ih =>
    simp only [strip] at he
    split at he
    next hd =>
      obtain ⟨h,hn,hx'⟩ := ih he
      have hv : n/p*p = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)
      refine ⟨?_,hn,hx'.trans (Nat.div_le_self ..)⟩
      calc
        n*p^v = (n/p*p)*p^v := by rw [hv]
        _ = (n/p)*p^(v+1) := by ring
        _ = x*p^w := h
    next hd =>
      cases he
      exact ⟨rfl,fun h => hd (Nat.mod_eq_zero_of_dvd h),le_rfl⟩

private theorem factor_zero (weight k acc : Nat) : factorWeight weight k 0 acc = 0 := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    have z : smallFactor 0 = 2 := rfl
    have str : strip 24 (0/2) 2 1 = (0,0) := by decide +kernel
    change factorWeight weight k (strip 24 (0/2) 2 1).1 _ = 0
    rw [str]
    exact ih _

private theorem prime_power_card {p : Nat} (hp : p.Prime) (k : Nat) :
    (p^k).divisors.card = k+1 := by
  simp [Nat.divisors_prime_pow hp]

theorem factorWeight_sound_of_primes (sf : ∀ n : Nat, 1 < n → n ≤ 1255520 → (smallFactor n).Prime ∧ smallFactor n ∣ n) (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card := by
  induction k generalizing n acc with
  | zero => exact False.elim (hok rfl)
  | succ k ih =>
    by_cases ho : n=1
    · subst n; simp [factorWeight]
    have hsf := sf n (by omega) hb
    let p := smallFactor n
    have hpp : p.Prime := hsf.1
    have hpn : p ∣ n := hsf.2
    by_cases eq : p = n
    · have pr : n.Prime := eq ▸ hpp
      have card := prime_power_card pr weight
      change smallFactor n = n at eq
      simp [factorWeight,ho,eq,card,Nat.mul_comm]
    generalize hs : strip 24 (n/p) p 1 = w
    obtain ⟨x,v⟩ := w
    have hstep : factorWeight weight (k+1) n acc = factorWeight weight k x (acc*(weight*v+1)) := by
      change smallFactor n ≠ n at eq
      simp only [factorWeight, ho, ↓reduceIte, eq]
      change factorWeight weight k (strip 24 (n/p) p 1).1 (acc*(weight*(strip 24 (n/p) p 1).2+1)) = _
      rw [hs]
    rw [hstep] at hok ⊢
    have hx : x ≠ 0 := by
      intro hh
      subst x
      exact hok (factor_zero weight k _)
    obtain ⟨hval,hcop,hx'⟩ := strip_sound hpp.one_lt hs hx
    have fac : n = x*p^v := by simpa [Nat.div_mul_cancel hpn] using hval
    rw [ih x _ (by omega) ((hx'.trans (Nat.div_le_self ..)).trans hb) hok]
    have cop := (hpp.coprime_iff_not_dvd.mpr hcop).symm
    have cp : (x^weight).Coprime (p^(v*weight)) := (cop.pow_left weight).pow_right _
    rw [fac, mul_pow, ← pow_mul, cp.card_divisors_mul, prime_power_card hpp]
    ring
end A355269

/- CountSound -/
namespace A355269
theorem factorWeight_sound (weight k n acc : Nat) (hp : 0 < n) (hb : n ≤ 1255520)
    (hok : factorWeight weight k n acc ≠ 0) :
    factorWeight weight k n acc = acc * (n^weight).divisors.card :=
  factorWeight_sound_of_primes smallFactor_spec weight k n acc hp hb hok
end A355269

/- FrontSound -/
namespace A355269

private theorem frontBits (x i : Nat) (hi : i < Nat.log2 (x ^^^ (x+1))) :
    x.testBit i = true := by
  induction x using Nat.strong_induction_on generalizing i with
  | h x ih =>
    let q := x/2
    by_cases h : x%2=0
    · have h0 : x = Nat.bit false q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      rw [h1,h0,Nat.xor_bit,Nat.xor_self] at hi
      change i < 0 at hi
      omega
    · have h0 : x = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit false (q+1) := by simp [Nat.bit_val,q]; omega
      have nn : q ^^^ (q+1) ≠ 0 := by
        intro hn
        have hw := congrArg (fun z : Nat => q ^^^ z) hn
        simp at hw
      have logstep : (Nat.bit true (q ^^^ (q+1))).log2 = (q ^^^ (q+1)).log2+1 := by
        rw [Nat.log2_def]
        simp only [Nat.bit_val,Bool.toNat_true]
        rw [if_pos (by omega), show (2*(q ^^^ (q+1))+1)/2 = (q ^^^ (q+1)) by omega]
      rw [h1,h0,Nat.xor_bit] at hi
      change i < (Nat.bit true (q ^^^ (q+1))).log2 at hi
      rw [logstep] at hi
      rw [h0]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        exact ih q (by dsimp [q]; omega) i (by omega)

def usedPosition (front bits j : Nat) : Prop :=
  j < front ∨ bits.testBit (j-front) = true

theorem insertFront_spec (front bits z j : Nat) (hz : front ≤ z) :
    usedPosition (insertFront front bits z).1 (insertFront front bits z).2 j ↔
      usedPosition front bits j ∨ j=z := by
  let b := bits ||| (1 <<< (z-front))
  let a := Nat.log2 (b ^^^ (b+1))
  change (j < front+a ∨ (b >>> a).testBit (j-(front+a))=true) ↔ _
  have marking (hj : front ≤ j) :
      b.testBit (j-front) = true ↔ bits.testBit (j-front) = true ∨ j=z := by
    have eqI : (z-front = j-front) ↔ j=z := by omega
    simp [b,Nat.one_shiftLeft,Nat.testBit_two_pow,eqI]
  by_cases hj : j < front
  · simp [usedPosition,hj,show j < front+a by omega]
  by_cases hl : j < front+a
  · have ok := frontBits b (j-front) (by change j-front < a; omega)
    have result := (marking (by omega)).mp ok
    simp only [hl,true_or,usedPosition,hj,false_or,true_iff]
    exact result
  · simp only [hl,false_or,Nat.testBit_shiftRight]
    rw [show a+(j-(front+a))=j-front by omega,marking (by omega)]
    simp [usedPosition,hj]

end A355269

/- MinSound -/
namespace A355269

def halfValue (normal : Bool) (j : Nat) : Nat :=
  if normal then (3*j-1)/2 else 3*j

theorem firstAvailable_spec (normal : Bool) (d fuel front bits : Nat)
    (ok : firstAvailable normal d fuel front bits ≠ 0) :
    ∃ i, firstAvailable normal d fuel front bits = halfValue normal (front+i) ∧
      bits.testBit i = false ∧ Nat.Coprime d (halfValue normal (front+i)) ∧
      ∀ j < i, bits.testBit j = true ∨ ¬ Nat.Coprime d (halfValue normal (front+j)) := by
  induction fuel generalizing front bits with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    change (if bits%2=0 && Nat.gcd d (halfValue normal front)==1 then
      halfValue normal front else firstAvailable normal d fuel (front+1) (bits/2)) ≠ 0 at ok
    change ∃ i, (if bits%2=0 && Nat.gcd d (halfValue normal front)==1 then _
      else firstAvailable normal d fuel (front+1) (bits/2)) = _ ∧ _
    by_cases hl : bits%2=0 ∧ Nat.gcd d (halfValue normal front)=1
    · have hb : bits.testBit 0 = false := by
        rw [← Bool.not_eq_true]
        rw [← Nat.mod_two_eq_one_iff_testBit_zero]; omega
      refine ⟨0,?_,hb,?_,by omega⟩
      · simp [hl.1,hl.2]; rfl
      · simpa [Nat.coprime_iff_gcd_eq_one] using hl.2
    · have hc : (decide (bits%2=0) && (Nat.gcd d (halfValue normal front)==1)) = false := by
        simpa using hl
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at ok ⊢
      obtain ⟨i,hi,hbits,hcop,hmin⟩ := ih _ _ ok
      have align (k : Nat) : front+k.succ = front+1+k := by omega
      refine ⟨i+1,?_,?_,?_,?_⟩
      · rw [align i]; exact hi
      · simpa [Nat.testBit_add_one] using hbits
      · rw [align i]; exact hcop
      · rintro (_|j) hj
        · simp only [Nat.add_zero]
          rw [← Nat.mod_two_eq_one_iff_testBit_zero,Nat.coprime_iff_gcd_eq_one]
          omega
        · rw [align j,Nat.testBit_add_one]; exact hmin j (by omega)

end A355269

/- StepSound -/
namespace A355269

def normalHalf (z : Nat) : Bool := z%3 != 0

def halfIndex (b : Bool) (z : Nat) : Nat := if b then z-z/3 else z/3

def State.front (s : State) (b : Bool) : Nat := if b then s.normalFront else s.thirdFront

def State.bits (s : State) (b : Bool) : Nat := if b then s.normalBits else s.thirdBits

def usedHalf (s : State) : Set Nat :=
  {z | 0 < z ∧ usedPosition (s.front (normalHalf z)) (s.bits (normalHalf z))
                              (halfIndex (normalHalf z) z)}

private theorem half_round (z : Nat) (hz : 0 < z) :
    halfValue (normalHalf z) (halfIndex (normalHalf z) z) = z := by
  by_cases h : z%3=0 <;> simp [normalHalf,halfIndex,halfValue,h] <;> omega

private theorem index_round (b : Bool) (j : Nat) (hj : 0 < j) :
    normalHalf (halfValue b j)=b ∧ halfIndex b (halfValue b j)=j ∧ 0 < halfValue b j := by
  cases b <;> simp [normalHalf,halfIndex,halfValue] <;> omega

private theorem half_mono (b : Bool) {i j : Nat} (h : i ≤ j) :
    halfValue b i ≤ halfValue b j := by cases b <;> simp [halfValue] <;> omega

def eligibleHalf (s : State) (d z : Nat) : Prop :=
  0 < z ∧ z ∉ usedHalf s ∧ d.Coprime z

theorem least_in_class (s : State) (d : Nat) (b : Bool)
    (hp : 0 < s.front b) {out : Nat}
    (he : firstAvailable b d 600 (s.front b) (s.bits b) = out) (hn : out ≠ 0) :
    IsLeast {z | eligibleHalf s d z ∧ normalHalf z = b} out := by
  have pos : firstAvailable b d 600 (s.front b) (s.bits b) ≠ 0 := he.trans_ne hn
  obtain ⟨i, hv, hbits, hcop, hmin⟩ := firstAvailable_spec b d 600 (s.front b) (s.bits b) pos
  let j := s.front b+i
  have hj : 0 < j := by dsimp [j]; omega
  have z : out = halfValue b j := he.symm.trans hv
  obtain ⟨hx,hi,hz⟩ := index_round b j hj
  rw [←z] at hx hi hz hcop
  constructor
  · refine ⟨⟨hz,?_,hcop⟩,hx⟩
    intro h
    have hh := h.2
    rw [hx,hi] at hh
    change j < s.front b ∨ (s.bits b).testBit (j-s.front b)=true at hh
    simp [j,hbits] at hh <;> omega
  · intro w hw
    obtain ⟨⟨hw,hu,hc⟩,hb⟩ := hw
    have nh : ¬usedPosition (s.front b) (s.bits b) (halfIndex b w) := by
      intro h
      apply hu
      exact ⟨hw,by simpa [hb] using h⟩
    have cw := half_round w hw
    rw [hb] at cw
    have low : s.front b ≤ halfIndex b w := by
      by_contra! cf
      exact nh (Or.inl cf)
    have upper : j ≤ halfIndex b w := by
      by_contra! cf
      let k := halfIndex b w-s.front b
      have kl : k < i := by dsimp [k,j] at *; omega
      have ha : s.front b+k=halfIndex b w := by dsimp [k]; omega
      rcases hmin k kl with old | no
      · exact nh (Or.inr old)
      · apply no
        rw [ha,cw]
        exact hc
    rw [z,←cw]
    exact half_mono b upper

theorem insert_used (s t : State) (z : Nat) (hz : 0 < z)
    (hzn : halfIndex (normalHalf z) z ≥ s.front (normalHalf z))
    (update : ∀ b, (t.front b,t.bits b) = if b=normalHalf z then
        insertFront (s.front b) (s.bits b) (halfIndex b z) else (s.front b,s.bits b)) :
    usedHalf t = insert z (usedHalf s) := by
  ext w
  by_cases hpos : 0 < w
  · change (_ ∧ _) ↔ w=z ∨ (_ ∧ _)
    simp only [hpos,true_and]
    by_cases hb : normalHalf w=normalHalf z
    · have h := update (normalHalf w)
      rw [if_pos hb] at h
      have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      have hlow : s.front (normalHalf w) ≤ halfIndex (normalHalf w) z := by simpa [hb] using hzn
      apply (insertFront_spec _ _ _ _ hlow).trans
      have eq : halfIndex (normalHalf w) w=halfIndex (normalHalf w) z ↔ w=z := by
        refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
        have hh := congrArg (halfValue (normalHalf w)) he
        rw [half_round w hpos,hb,half_round z hz] at hh
        exact hh
      rw [eq,or_comm]
    · have h := update (normalHalf w)
      rw [if_neg hb] at h
      have hh := Prod.mk.inj h
      rw [hh.1,hh.2]
      simp [show w ≠ z from fun he => hb (congrArg normalHalf he)]
  · change (_ ∧ _) ↔ w=z ∨ (_ ∧ _)
    simp [hpos,show w ≠ z by omega]

end A355269

/- StepRaw -/
namespace A355269

def candidate (s : State) (d : Nat) : Option Nat :=
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
    if d%3=0 then some normal else
      let third := firstAvailable false d 600 s.thirdFront s.thirdBits
      if third=0 then none else some (min normal third)

def advance (s : State) (z : Nat) : State :=
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

private def advanceOption (s : State) (z : Nat) : Option State :=
  let v := 2*z
  let t := Nat.sqrt v
  let square := t*t==v
  let u := if square then s.oddRoot else s.oddRoot+2
  let r := if square then t else u
  if z%3=0 then
    let b := insertFront s.thirdFront s.thirdBits (z/3)
    some ⟨u,r,s.normalFront,s.normalBits,b.1,b.2⟩
  else
    let b := insertFront s.normalFront s.normalBits (z-z/3)
    some ⟨u,r,b.1,b.2,s.thirdFront,s.thirdBits⟩

private theorem bindAdvance (s : State) (q : Option Nat) :
    q.bind (advanceOption s) = q.map (advance s) := by
  cases q with
  | none => rfl
  | some z =>
    change advanceOption s z = some (advance s z)
    unfold advanceOption advance
    split <;> rfl

theorem step_eq_map (s : State) :
    step s = (candidate s (factorGcd 24 s.root 1)).map (advance s) := by
  simp only [step,candidate]
  split
  · rfl
  · split
    · exact bindAdvance s (some _)
    · split
      · rfl
      · exact bindAdvance s (some _)

private theorem normal_bound (d fuel front bits : Nat) :
    firstAvailable true d fuel front bits ≤ 3*(front+fuel)/2 := by
  induction fuel generalizing front bits with
  | zero => simp [firstAvailable]
  | succ fuel ih =>
    simp only [firstAvailable,↓reduceIte]
    split
    · omega
    · have h := ih (front+1) (bits/2)
      rw [show front+fuel.succ=front+1+fuel by omega]
      exact h

private theorem candidate_bound (s : State) (d z : Nat) (h : candidate s d = some z) :
    z ≤ 3*(s.normalFront+600)/2 := by
  have w := normal_bound d 600 s.normalFront s.normalBits
  simp only [candidate] at h
  split at h
  next => contradiction
  next =>
    split at h
    next => cases h; exact w
    next =>
      split at h
      next => contradiction
      next => cases h; exact (Nat.min_le_left ..).trans w

theorem step_mono {s t : State} (he : step s = some t) :
    s.oddRoot ≤ t.oddRoot ∧ s.normalFront ≤ t.normalFront := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    by_cases o : z%3=0 <;> by_cases p : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,p,insertFront]

theorem step_root_cap {s t : State} (he : step s = some t)
    (ho : t.oddRoot ≤ 1255515) (hn : s.normalFront ≤ 630000) : t.root ≤ 1255520 := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    have hbound := candidate_bound s _ z h
    have zcap : (2*z).sqrt ≤ 1255520 := by
      have sq := Nat.sqrt_le (2*z)
      by_contra! large
      have x := Nat.mul_le_mul large large
      omega
    by_cases o : z%3=0 <;> by_cases p : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,p] at ho ⊢ <;> omega

end A355269

/- StepFinal -/
namespace A355269

private theorem candidate_least (s : State) {d z : Nat} (h1 : 0 < s.normalFront)
    (h2 : 0 < s.thirdFront) (he : candidate s d = some z) :
    d ≠ 0 ∧ IsLeast {w | eligibleHalf s d w} z := by
  let n := firstAvailable true d 600 s.normalFront s.normalBits
  let t := firstAvailable false d 600 s.thirdFront s.thirdBits
  change (if d=0 || n=0 then none else if d%3=0 then some n
    else if t=0 then none else some (min n t)) = some z at he
  by_cases hd : d=0
  · simp [hd] at he
  by_cases hn : n=0
  · simp [hn] at he
  have nL := least_in_class s d true h1 (show firstAvailable true d 600 (s.front true) (s.bits true)=n by rfl) hn
  refine ⟨hd,?_⟩
  simp only [hd, hn, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at he
  by_cases three : d%3=0
  · simp [three] at he
    subst z
    refine ⟨nL.1.1,?_⟩
    intro w hw
    have oddclass : normalHalf w = true := by
      by_contra! h
      have dv : 3 ∣ w := Nat.dvd_of_mod_eq_zero (by simpa [normalHalf] using h)
      have dvc : 3 ∣ d := Nat.dvd_of_mod_eq_zero three
      have bad := Nat.dvd_gcd dvc dv
      rw [hw.2.2.gcd_eq_one] at bad
      omega
    exact nL.2 ⟨hw,oddclass⟩
  · simp only [three,↓reduceIte] at he
    by_cases ht : t=0
    · simp [ht] at he
    simp [ht] at he
    subst z
    have tL := least_in_class s d false h2 (show firstAvailable false d 600 (s.front false) (s.bits false)=t by rfl) ht
    constructor
    · rcases le_total n t with le | le
      · simpa [min_eq_left le] using nL.1.1
      · simpa [min_eq_right le] using tL.1.1
    · intro w hw
      cases hc : normalHalf w
      · exact (Nat.min_le_right ..).trans (tL.2 ⟨hw,hc⟩)
      · exact (Nat.min_le_left ..).trans (nL.2 ⟨hw,hc⟩)

private theorem advance_update (s : State) {z : Nat} (hz : 0 < z) (fresh : z ∉ usedHalf s) :
    usedHalf (advance s z) = insert z (usedHalf s) := by
  apply insert_used s (advance s z) z hz
  · by_contra! h
    exact fresh ⟨hz,Or.inl h⟩
  · intro b
    by_cases h : z%3=0 <;> cases b <;>
      simp [advance,normalHalf,h,State.front,State.bits,halfIndex]

theorem step_sound {s t : State} (he : step s = some t) (h1 : 0 < s.normalFront)
    (h2 : 0 < s.thirdFront) (hr : 0 < s.root) (hb : s.root≤1255520) :
    ∃ z, IsLeast {w : Nat | 0 < w ∧ w ∉ usedHalf s ∧ w.Coprime (s.root^2).divisors.card} z ∧
      usedHalf t = insert z (usedHalf s) ∧
      t.oddRoot = (if (2*z).sqrt*(2*z).sqrt = 2*z then s.oddRoot else s.oddRoot+2) ∧
      t.root = (if (2*z).sqrt*(2*z).sqrt = 2*z then (2*z).sqrt else s.oddRoot+2) ∧
      0 < t.normalFront ∧ 0 < t.thirdFront := by
  rw [step_eq_map] at he
  cases h : candidate s (factorGcd 24 s.root 1) with
  | none => simp [h] at he
  | some z =>
    simp [h] at he
    subst t
    obtain ⟨hd,least⟩ := candidate_least s h1 h2 h
    let d := (s.root^2).divisors.card
    have dd : factorGcd 24 s.root 1 = d := by
      rw [factorGcd_eq] at hd ⊢
      simpa [d] using factorWeight_sound 2 24 s.root 1 hr hb hd
    have min2 : IsLeast {w : Nat | 0 < w ∧ w ∉ usedHalf s ∧ w.Coprime d} z := by
      simpa [eligibleHalf,dd,Nat.coprime_comm] using least
    refine ⟨z,min2,advance_update s min2.1.1 min2.1.2.1,?_,?_,?_,?_⟩ <;>
      by_cases o : z%3=0 <;> by_cases hsq : (2*z).sqrt*(2*z).sqrt=2*z <;>
      simp [advance,o,insertFront,hsq] <;> omega

end A355269

/- DivisorBound -/
namespace A355
open Finset

theorem divisor_count_bound {n B : ℕ} (h : n ≤ B * B) : n.divisors.card ≤ 2*B := by
  let small := Icc 1 B
  have sub : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro x hx
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨k,hk⟩ := hd
    have hx' : 0 < x := Nat.pos_of_mem_divisors hx
    by_cases hh : x ≤ B
    · exact mem_union_left _ (mem_Icc.mpr ⟨hx', hh⟩)
    · have hsmall : k ≤ B := by nlinarith
      have hk' : k ≠ 0 := by rintro rfl; simp_all
      refine mem_union_right _ (mem_image.mpr ⟨k, mem_Icc.mpr ⟨by omega,hsmall⟩, ?_⟩)
      rw [hk, Nat.mul_div_cancel _ (by omega)]
  calc
    n.divisors.card ≤ _ := card_le_card sub
    _ ≤ small.card + (small.image (n / ·)).card := card_union_le ..
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = 2*B := by simp [small, Nat.card_Icc]; omega

def oddFactors (n : ℕ) : Finset ℕ := n.primeFactors.erase 2
def smallPrimes : Finset ℕ := {3,5,7,11,13,17}

theorem oddFactors_prime {n p : ℕ} (h : p ∈ oddFactors n) : p.Prime ∧ p ≠ 2 := by
  obtain ⟨hn,hp⟩ := mem_erase.mp h
  exact ⟨Nat.prime_of_mem_primeFactors hp,hn⟩

theorem largeFactor {n p : ℕ} (h : p ∈ oddFactors n) (h' : p ∉ smallPrimes) : 19 ≤ p := by
  obtain ⟨hp,hn⟩ := oddFactors_prime h
  by_contra! hb
  interval_cases p <;> contradiction

theorem count_odd_factors {d : ℕ} (hd : d < 4849845) : (oddFactors d).card ≤ 6 := by
  classical
  by_cases hz : d = 0
  · simp [hz, oddFactors]
  have smallBound : ∀ I ∈ smallPrimes.powerset, 4849845 ≤ (∏ p ∈ I, p) * 19^(7-I.card) := by
    decide +kernel
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eql : I ∪ J = oddFactors d := by ext p; simp [I, J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [←eql,card_union_of_disjoint hIJ]
  by_contra! hc
  have hpow : 19^(7-I.card) ≤ 19^J.card := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 19^J.card ≤ ∏ p ∈ J,p := by
    calc
      _ = ∏ _p ∈ J,19 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have hDv : (∏ p ∈ oddFactors d, p) ∣ d := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)) (Nat.prod_primeFactors_dvd d)
  have leD := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDv
  rw [←eql,prod_union hIJ] at leD
  have hlow := smallBound I (mem_powerset.mpr hI)
  exact (not_le_of_gt hd) (hlow.trans ((Nat.mul_le_mul_left _ (hpow.trans hJ)).trans leD))

theorem count_four_factors {d : ℕ} (hd : d < 15015) : (oddFactors d).card ≤ 4 := by
  classical
  by_cases hz : d = 0
  · simp [hz, oddFactors]
  have smallBound : ∀ I ∈ smallPrimes.powerset, 15015 ≤ (∏ p ∈ I, p) * 19^(5-I.card) := by
    decide +kernel
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eql : I ∪ J = oddFactors d := by ext p; simp [I, J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [←eql,card_union_of_disjoint hIJ]
  by_contra! hc
  have hpow : 19^(5-I.card) ≤ 19^J.card := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 19^J.card ≤ ∏ p ∈ J,p := by
    calc
      _ = ∏ _p ∈ J,19 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have hDv : (∏ p ∈ oddFactors d, p) ∣ d := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)) (Nat.prod_primeFactors_dvd d)
  have leD := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDv
  rw [←eql,prod_union hIJ] at leD
  have hlow := smallBound I (mem_powerset.mpr hI)
  exact (not_le_of_gt hd) (hlow.trans ((Nat.mul_le_mul_left _ (hpow.trans hJ)).trans leD))

end A355

/- DivisorParity -/
namespace A355
open Finset

theorem square_of_odd_count {n : ℕ} (hn : n ≠ 0) (hh : ¬ 2 ∣ n.divisors.card) :
    IsSquare n := by
  rw [Nat.card_divisors hn] at hh
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have h : ¬ 2 ∣ n.factorization p + 1 := fun hx =>
      hh ((Nat.prime_two.prime.dvd_finsetProd_iff _).mpr ⟨p,hp,hx⟩)
    rw [even_iff_two_dvd]
    by_contra hh
    apply h
    omega
  rw [← Nat.prod_factorization_pow_eq_self hn]
  exact Finset.isSquare_prod _ fun p hp => (he p (by simpa using hp)).isSquare_pow _

theorem odd_count_of_square {n : ℕ} (hn : n ≠ 0) (hs : IsSquare n) : ¬ 2 ∣ n.divisors.card := by
  obtain ⟨x,rfl⟩ := hs
  have hx : x ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.card_divisors hn, Nat.prime_two.prime.dvd_finsetProd_iff]
  rintro ⟨p,_,hp⟩
  rw [Nat.factorization_mul hx hx, Finsupp.add_apply] at hp
  omega

/-- If no kth prime power divides n, each prime dividing the divisor count is at most k. -/
theorem factor_count_le {n k p : ℕ} (hn : n ≠ 0)
    (h : ∀ q ∈ n.primeFactors, ¬ q^k ∣ n)
    (hp : p ∈ oddFactors n.divisors.card) : p ≤ k := by
  have hprime := (oddFactors_prime hp).1
  obtain ⟨_, hd, _⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
  rw [Nat.card_divisors hn,hprime.prime.dvd_finsetProd_iff] at hd
  obtain ⟨q,hq,hd⟩ := hd
  have hsmall := mt ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn).mpr (h q hq)
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
  omega

theorem count_threshold {n k C : ℕ} (hn : n ≠ 0) (hk : (k,C) ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)))
    (h : ∀ q ∈ n.primeFactors, ¬ q^k ∣ n) : (oddFactors n.divisors.card).card ≤ C := by
  have sub : oddFactors n.divisors.card ⊆ (range (k+1)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := factor_count_le hn h hp; omega),oddFactors_prime hp⟩
  have data : ∀ a ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)),
      ((range (a.1+1)).filter (fun p => Nat.Prime p ∧ p ≠ 2)).card ≤ a.2 := by decide +kernel
  exact (card_le_card sub).trans (data _ hk)

end A355

/- Gap355 -/
namespace A355
open Finset

def badIndices (start stride width p : ℕ) : Finset ℕ :=
  (range width).filter fun i => p ∣ start + stride*i

theorem bad_card (start stride width p : ℕ) (cop : p.Coprime stride) :
    (badIndices start stride width p).card ≤ (width-1)/p+1 := by
  have H := card_le_card_of_injOn (s := badIndices start stride width p)
    (t := range ((width-1)/p+1)) (fun i => i/p) ?_ ?_
  · simpa using H
  · intro i hi
    obtain ⟨hi',_⟩ := mem_filter.mp hi
    have hh : i < width := mem_range.mp hi'
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  · intro x hx y hy eq
    obtain ⟨_,dx⟩ := mem_filter.mp hx
    obtain ⟨_,dy⟩ := mem_filter.mp hy
    have H := (Nat.modEq_zero_iff_dvd.mpr dx).trans (Nat.modEq_zero_iff_dvd.mpr dy).symm
    have rem : x%p=y%p := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' start H)
    change x / p = y / p at eq
    calc x = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
         _ = y%p+p*(y/p) := by rw [rem,eq]
         _ = y := Nat.mod_add_div y p

def profile (N K : ℕ) : Prop := (N,K) ∈ ([(1,0),(2,1),(3,2),(5,3),(9,4),(30,6)] : List (ℕ × ℕ))

private theorem numeric :
    ∀ nk ∈ ([(1,0),(2,1),(3,2),(5,3),(9,4),(30,6)] : List (ℕ × ℕ)),
    ∀ I ∈ smallPrimes.powerset, I.card ≤ nk.2 →
    (∑ p ∈ I, ((nk.1-1)/p+1)) + (nk.2-I.card)*((nk.1-1)/19+1) < nk.1 := by decide +kernel

theorem sum_gap {d N K : ℕ} (prof : profile N K) (bound : (oddFactors d).card ≤ K) :
    ∑ p ∈ oddFactors d, ((N-1)/p+1) < N := by
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eq : I ∪ J = oddFactors d := by ext p; simp [I,J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [← eq,card_union_of_disjoint hIJ]
  have hJ : (∑ p ∈ J, ((N-1)/p+1)) ≤ J.card*((N-1)/19+1) := by
    calc
      _ ≤ ∑ _p ∈ J, ((N-1)/19+1) := sum_le_sum fun p hp => by
        have h19 := largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
        exact Nat.add_le_add_right (Nat.div_le_div_left h19 (by decide)) 1
      _ = _ := by simp
  rw [← eq, sum_union hIJ]
  have hJK : J.card ≤ K-I.card := by omega
  refine lt_of_le_of_lt (Nat.add_le_add_left (hJ.trans (Nat.mul_le_mul_right _ hJK)) _) ?_
  exact numeric (N,K) prof I (mem_powerset.mpr hI) (by omega)

theorem gap {start stride d N K : ℕ} (hd : d ≠ 0) (prof : profile N K)
    (hb : (oddFactors d).card ≤ K)
    (hstride : ∀ p ∈ oddFactors d, p.Coprime stride)
    (hpar : ∀ i < N, ¬ (2 ∣ d ∧ 2 ∣ start+stride*i)) :
    ∃ i < N, (start+stride*i).Coprime d := by
  by_contra! hyp
  let bad := fun p => badIndices start stride N p
  have hcover : range N ⊆ (oddFactors d).biUnion bad := by
    intro i hi
    have hiN := mem_range.mp hi
    obtain ⟨p, hp, hx, hdp⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hyp i hiN)
    have hne : p ≠ 2 := by rintro rfl; exact hpar i hiN ⟨hdp, hx⟩
    refine mem_biUnion.mpr ⟨p, mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,hdp,hd⟩⟩,?_⟩
    exact mem_filter.mpr ⟨hi,hx⟩
  have hc := (card_le_card hcover).trans card_biUnion_le
  have hh := hc.trans (sum_le_sum (fun p hp => bad_card start stride N p (hstride p hp)))
  simp only [card_range] at hh
  exact (not_le_of_gt (sum_gap prof hb)) hh

end A355

/- Sequence355 -/
namespace A355
noncomputable section
open OMA.S_oeis_a355269 Finset

/- The basic least-unused and injectivity lemmas below are adapted from samyycX, upstream PR 112776. -/
lemma next_spec (l : List ℕ) (h : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ Nat.Coprime (next l) (l.headD 0).divisors.card := by
  let d := (l.headD 0).divisors.card
  have hd : 0 < d := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne'⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (l.sum + d + 1)
  have hfree : p ∉ l := by
    intro hpMem
    have := List.le_sum_of_mem hpMem
    omega
  have hc := hprime.coprime_iff_not_dvd.mpr (fun hdiv => by
    have := Nat.le_of_dvd hd hdiv
    omega)
  exact Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m d})
    ⟨p, hprime.pos, hfree, hc⟩

lemma s_zero : a 1 = 1 := rfl

lemma s_pos (n : ℕ) : 0 < a (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec (terms n) ih).1

lemma s_novel (n : ℕ) : a (n + 2) ∉ terms n :=
  (next_spec (terms n) (s_pos n)).2.1

lemma mem_terms {n x : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a (i + 1) = x := by
  induction n with
  | zero => simp [terms, s_zero, eq_comm]
  | succ n ih =>
    change x ∈ a (n + 2) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.le_succ_iff.mp hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl

lemma s_inj : Function.Injective (fun n : ℕ => a (n + 1)) := by
  suffices h : ∀ i j, i < j → a (i + 1) ≠ a (j + 1) by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hlt
    · exact (h _ _ hlt he).elim
    · exact heq
    · exact (h _ _ hlt he.symm).elim
  intro i j hi he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact s_novel j (mem_terms.mpr ⟨i, by omega, he⟩)

lemma s_le {n m : ℕ} (hm : 0 < m) (hfree : m ∉ terms n)
    (hc : Nat.Coprime m (a (n + 1)).divisors.card) : a (n + 2) ≤ m :=
  Nat.sInf_le ⟨hm, hfree, hc⟩


abbrev b (n : ℕ) := a (n+1)

def Hyp : Prop :=
  (∀ i, IsSquare (b i) → Even (b (i+1))) ∧
  (∀ i, IsSquare (b i) → IsSquare (b (i+1)) → ¬ (Even (b i) ↔ Even (b (i+1))))

theorem successor_coprime (i : ℕ) : (b (i+1)).Coprime (b i).divisors.card :=
  (next_spec (terms i) (s_pos i)).2.2

theorem needs_square {i : ℕ} (hv : Even (b (i+1))) : IsSquare (b i) := by
  apply square_of_odd_count (s_pos i).ne'
  intro h
  have hd := Nat.dvd_gcd hv.two_dvd h
  rw [(successor_coprime i).gcd_eq_one] at hd
  omega

noncomputable def reserve (x : ℕ) : ℕ := if IsSquare x then if Even x then 1 else 2 else 0
noncomputable def oddSquare (x : ℕ) : ℕ := if ¬ Even x ∧ IsSquare x then 1 else 0
def evenBit (x : ℕ) : ℕ := if Even x then 1 else 0

theorem reserve_step (h : Hyp) (i : ℕ) :
    evenBit (b (i+1)) + reserve (b (i+1)) ≤ 2 * oddSquare (b (i+1)) + reserve (b i) := by
  have h1 := h.1 i
  have h2 := h.2 i
  have h3 := @needs_square i
  by_cases e : Even (b i) <;> by_cases f : Even (b (i+1)) <;>
    by_cases p : IsSquare (b i) <;> by_cases q : IsSquare (b (i+1)) <;>
    simp only [evenBit,reserve,oddSquare,e,f,p,q,if_true,if_false,not_true_eq_false,not_false_eq_true,
      and_true,true_and,and_false,false_and,not_false_eq_true,iff_true,iff_false,true_implies,
      false_implies] at h1 h2 h3 ⊢ <;> first | contradiction | decide

theorem evens_le_squares (h : Hyp) (t : ℕ) :
    (∑ i ∈ range (t+1), evenBit (b i)) + reserve (b t) ≤
      2 * (∑ i ∈ range (t+1), oddSquare (b i)) := by
  induction t with
  | zero =>
    change (∑ i ∈ range 1, evenBit (b i)) + reserve (b 0) ≤ 2 * (∑ i ∈ range 1, oddSquare (b i))
    rw [Finset.sum_range_one,Finset.sum_range_one]
    decide
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i => oddSquare (b i))]
    have := reserve_step h t
    omega

end
end A355

/- Covered355 -/
namespace A355
open OMA.S_oeis_a355269

/- This independent coverage argument is due to samyycX, PR 112776. -/
lemma before_prime {p : ℕ} (hp : p.Prime) (n : ℕ) (hf : p ∉ terms n) : a (n + 1) < p := by
  induction n with
  | zero => exact hp.one_lt
  | succ n ih =>
    have hprev : p ∉ terms n := fun h => hf (by simp [terms, h])
    have hn := ih hprev
    have hd : 0 < (a (n + 1)).divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (s_pos n).ne'⟩
    have hc : Nat.Coprime p (a (n + 1)).divisors.card :=
      hp.coprime_iff_not_dvd.mpr (fun hdiv => by
        have := Nat.le_of_dvd hd hdiv
        have := Nat.card_divisors_le_self (a (n + 1))
        omega)
    have hl := s_le hp.pos hprev hc
    have hne : a (n + 2) ≠ p := fun e => hf (mem_terms.mpr ⟨_, le_rfl, e⟩)
    exact lt_of_le_of_ne hl hne

lemma grows (b : ℕ) : ∃ N, ∀ n ≥ N, b < a (n + 1) :=
  Filter.eventually_atTop.mp (s_inj.nat_tendsto_atTop.eventually (Filter.eventually_gt_atTop b))

lemma prime_covered {p : ℕ} (hp : p.Prime) : ∃ n, a (n + 1) = p := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows p
  exact (before_prime hp N (fun h => by
    obtain ⟨n, _, hn⟩ := mem_terms.mp h
    exact habs n hn)).not_gt (hN N le_rfl)

lemma covered_of_triggers {m : ℕ} (hm : 0 < m)
    (triggers : ∀ B, ∃ x > B, (∃ n, a (n + 1) = x) ∧ Nat.Coprime m x.divisors.card) :
    ∃ n, a (n + 1) = m := by
  by_contra! habs
  obtain ⟨N, hN⟩ := grows m
  obtain ⟨x, hx, ⟨n, hn⟩, hc⟩ := triggers (terms N).sum
  have hlate : N ≤ n := by
    by_contra! he
    have hxmem := mem_terms.mpr ⟨n, he.le, hn⟩
    exact (List.le_sum_of_mem hxmem).not_gt hx
  have hfree : m ∉ terms n := by
    intro h
    obtain ⟨k, _, hk⟩ := mem_terms.mp h
    exact habs k hk
  have hchoose := s_le hm hfree (hn.symm ▸ hc)
  exact hchoose.not_gt (hN (n+1) (by omega))

lemma odd_covered {m : ℕ} (hm : Odd m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers (show 0 < m from hm.pos)
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  refine ⟨p, by omega, prime_covered hp, ?_⟩
  have hd : p.divisors.card = 2 := by
    rw [hp.divisors]
    simp [Ne.symm hp.ne_one]
  simpa [hd] using hm.coprime_two_right

lemma covered {m : ℕ} (hm : 0 < m) : ∃ n, a (n + 1) = m := by
  apply covered_of_triggers hm
  intro B
  obtain ⟨r, hrB, hr⟩ := Nat.exists_infinite_primes (max m B + 1)
  let x := 3 ^ (r - 1)
  have hx : B < x := by
    have hlt : r - 1 < 2 ^ (r - 1) := Nat.lt_two_pow_self
    have hle : 2 ^ (r - 1) ≤ x := Nat.pow_le_pow_left (by decide) _
    omega
  have hd : x.divisors.card = r := by
    dsimp [x]
    rw [Nat.divisors_prime_pow (by decide : Nat.Prime 3)]
    simp only [Finset.card_map, Finset.card_range]
    have := hr.two_le
    omega
  have ho : Odd x := (by decide : Odd (3 : ℕ)).pow
  refine ⟨x, hx, odd_covered ho, ?_⟩
  rw [hd, Nat.coprime_comm, hr.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd hm h
  omega

end A355

/- IntervalBasics -/
namespace A355

def oddBlock (c y : ℕ) := (Finset.Ioc c y).filter (fun n => n%2=1)
def qCount (c y k : ℕ) : ℕ := ((oddBlock c y).filter
  (fun n => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p^k ∣ n)).card
noncomputable def squareCount (c y : ℕ) : ℕ := by
  classical exact ((oddBlock c y).filter IsSquare).card

private theorem mem_oddBlock {c y n : ℕ} :
    n ∈ oddBlock c y ↔ (c < n ∧ n≤y) ∧ n%2=1 := by
  simp [oddBlock]

theorem odd_multiples_le (c y L v : ℕ) (hy : y=c+2*L) (hv : 0 < v) :
    ((oddBlock c y).filter (v ∣ ·)).card ≤ L/v+1 := by
  classical
  let B := (oddBlock c y).filter (v ∣ ·)
  by_cases hn : B.Nonempty
  · let m := B.min' hn
    have hm : m ∈ oddBlock c y ∧ v ∣ m := Finset.mem_filter.mp (B.min'_mem hn)
    have hm' := mem_oddBlock.mp hm.1
    let f := fun n : ℕ => (n-m)/(2*v)
    have recover (n : ℕ) (h : n ∈ B) : n = m + 2*v*f n := by
      have hge : m ≤ n := B.min'_le n h
      obtain ⟨h',b,hb⟩ := Finset.mem_filter.mp h
      obtain ⟨b₀,h₀⟩ := hm.2
      have hnodd := (mem_oddBlock.mp h').2
      have hmod : b%2=1 ∧ b₀%2=1 := by
        rw [hb,Nat.mul_mod] at hnodd
        have hm1 := hm'.2
        rw [h₀,Nat.mul_mod] at hm1
        have hv1 : v%2=0 ∨ v%2=1 := by omega
        rcases hv1 with h₁ | h₁ <;> simp [h₁] at hnodd hm1 <;> omega
      have hbg : b₀ ≤ b := Nat.le_of_mul_le_mul_left (by simpa [h₀,hb] using hge) hv
      have hdvd : 2*v ∣ n-m := by
        refine ⟨(b-b₀)/2,?_⟩
        rw [hb,h₀,←Nat.mul_sub]
        have he : b-b₀=((b-b₀)/2)*2 := by omega
        calc
          v*(b-b₀) = v*(((b-b₀)/2)*2) := congrArg (v*·) he
          _ = _ := by ring
      have hz := Nat.div_mul_cancel hdvd
      dsimp [f]; rw [Nat.mul_comm (2*v),hz]; omega
    have hmap : ∀ n ∈ B, f n ∈ Finset.range (L/v+1) := by
      intro n hn
      have hi := (mem_oddBlock.mp (Finset.mem_filter.mp hn).1).1
      have he := recover n hn
      rw [Finset.mem_range]
      suffices v*f n ≤ L by
        have := (Nat.le_div_iff_mul_le hv).2 (by simpa [Nat.mul_comm] using this : f n * v ≤ L)
        omega
      nlinarith [hm'.1.1,hi.2]
    have hin : Set.InjOn f B := by
      intro n hn z hz he
      have h1 := recover n hn
      have h2 := recover z hz
      rw [he] at h1
      omega
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmap hin
  · have h : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change B.card ≤ _
    simp [h]

theorem square_interval (c y L s : ℕ) (hy : y=c+2*L) (hs : 0 < s)
    (hlo : (s+2)^2≤y) : squareCount c y ≤ L/s+1 := by
  classical
  let S := (oddBlock c y).filter IsSquare
  let R := y.sqrt
  let f := fun n : ℕ => (R-n.sqrt)/2
  have hR : s ≤ R := Nat.le_sqrt.mpr (by nlinarith)
  have prop (n : ℕ) (hn : n ∈ S) : n.sqrt*n.sqrt=n ∧ n.sqrt%2=1 ∧ n.sqrt≤R := by
    obtain ⟨hh,⟨u,hu⟩⟩ := Finset.mem_filter.mp hn
    have ho := mem_oddBlock.mp hh
    have hrt : n.sqrt=u := by rw [hu,Nat.sqrt_eq]
    have hodd : u%2=1 := by
      have he := ho.2
      rw [hu,Nat.mul_mod] at he
      by_contra h
      have : u%2=0 := by omega
      simp [this] at he
    exact ⟨by rw [hrt,hu],by simpa [hrt] using hodd,Nat.sqrt_le_sqrt ho.1.2⟩
  have hmap : ∀ n ∈ S, f n ∈ Finset.range (L/s+1) := by
    intro n hn
    have h := prop n hn
    have hlo' := (mem_oddBlock.mp (Finset.mem_filter.mp hn).1).1
    have hR₂ : R*R ≤ y := Nat.sqrt_le y
    have hm := Nat.mul_le_mul_right (R-n.sqrt) hR
    have he : R = (R-n.sqrt)+n.sqrt := by omega
    have hd : 2*(f n) ≤ R-n.sqrt := by dsimp [f]; omega
    have hu := Nat.mul_le_mul_left s hd
    have hu' : f n*s ≤ L := by nlinarith [h.1]
    have := (Nat.le_div_iff_mul_le hs).mpr hu'
    simpa only [Finset.mem_range] using Nat.lt_succ_of_le this
  have hin : Set.InjOn f S := by
    intro n hn z hz he
    have hn' := prop n hn
    have hz' := prop z hz
    dsimp [f] at he
    have := show n.sqrt=z.sqrt by omega
    rw [←hn'.1,←hz'.1,this]
  simpa only [Finset.card_range,squareCount] using Finset.card_le_card_of_injOn f hmap hin

end A355

/- IntervalRoots -/
namespace A355

def roots (y k : ℕ) := (Finset.range y).filter (fun i => (2*i+3).Prime ∧ (2*i+3)^k ≤ y)

private theorem root_bound {s y h i : ℕ} (hy : y ≤ (s+3)^2) (hi : i ∈ roots y (2*h)) :
    (2*i+3)^h ≤ s+3 := by
  have hp := (Finset.mem_filter.mp hi).2.2
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [←pow_mul,Nat.mul_comm h 2]
  exact hp.trans hy

theorem roots_two {s y : ℕ} (hy : y ≤ (s+3)^2) : 3*(roots y 2).card ≤ s+6 := by
  let R := roots y 2
  let f := fun i : ℕ => i-i/3
  have hmod (i : ℕ) (hi : i ∈ R) : i=0 ∨ i%3≠0 := by
    by_contra! hh
    have hp := (Finset.mem_filter.mp hi).2.1
    have hd : 3 ∣ 2*i+3 := Nat.dvd_of_mod_eq_zero (by omega)
    have he := (Nat.dvd_prime hp).mp hd
    omega
  have map : Set.MapsTo f R (Finset.range (s/3+2)) := by
    intro i hi
    have h := root_bound (h:=1) hy hi
    rw [pow_one] at h
    change f i ∈ Finset.range _
    rw [Finset.mem_range]
    dsimp [f]; omega
  have inj : Set.InjOn f R := by
    intro i hi j hj he
    have h1 := hmod i hi
    have h2 := hmod j hj
    dsimp [f] at he; omega
  have hh := Finset.card_le_card_of_injOn f map inj
  rw [Finset.card_range] at hh
  change 3*R.card ≤ s+6
  omega

private theorem roots_scaled {s y h C : ℕ} (hy : y ≤ (s+3)^2) (hC : 0 < C)
    (hb : ∀ p : ℕ, p^h ≤ s+3 → C*p ≤ s) : 2*C*(roots y (2*h)).card ≤ s := by
  let K := s/(2*C)
  have hsub : roots y (2*h) ⊆ Finset.range K := by
    intro i hi
    have h := hb (2*i+3) (root_bound hy hi)
    have h' : (i+1)*(2*C) ≤ s := by nlinarith
    have hh := (Nat.le_div_iff_mul_le (show 0<2*C by omega)).mpr h'
    exact Finset.mem_range.mpr (by dsimp [K];omega)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_range] at hh
  have := Nat.mul_le_mul_left (2*C) hh
  exact this.trans (Nat.mul_div_le s (2*C))

theorem roots_four {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    50*(roots y 4).card ≤ s := by
  apply roots_scaled (h:=2) (C:=25) hy (by decide)
  intro p hp
  by_cases h : 40≤p
  · nlinarith [Nat.mul_le_mul_left p h]
  · omega

theorem roots_six {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    160*(roots y 6).card ≤ s := by
  apply roots_scaled (h:=3) (C:=80) hy (by decide)
  intro p hp
  by_cases h : 13≤p
  · have hb : 169 ≤ p^2 := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_ten {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 1000 ≤ s) :
    400*(roots y 10).card ≤ s := by
  apply roots_scaled (h:=5) (C:=200) hy (by decide)
  intro p hp
  by_cases h : 6≤p
  · have hb : 1296 ≤ p^4 := Nat.pow_le_pow_left h 4
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_four_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    30*(roots y 4).card ≤ s := by
  apply roots_scaled (h:=2) (C:=15) hy (by decide)
  intro p hp
  by_cases h : 17≤p
  · nlinarith [Nat.mul_le_mul_left p h]
  · omega

theorem roots_six_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    76*(roots y 6).card ≤ s := by
  apply roots_scaled (h:=3) (C:=38) hy (by decide)
  intro p hp
  by_cases h : 7≤p
  · have hb : 49 ≤ p^2 := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

theorem roots_ten_small {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 250 ≤ s) :
    160*(roots y 10).card ≤ s := by
  apply roots_scaled (h:=5) (C:=80) hy (by decide)
  intro p hp
  by_cases h : 4≤p
  · have hb : 256 ≤ p^4 := Nat.pow_le_pow_left h 4
    nlinarith [Nat.mul_le_mul_left p hb]
  · omega

end A355

/- IntervalQ -/
namespace A355


private theorem reciprocal_sum (b : ℕ) :
    ∑ i ∈ Finset.range b, (1:ℚ)/((i+1)*(i+2)) = 1-1/(b+1) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem q_bound (c y L e : ℕ) (hy : y=c+2*L) :
    (4*(3:ℚ)^e)*((qCount c y (e+2):ℚ) - (roots y (e+2)).card) ≤ L := by
  classical
  let R := roots y (e+2)
  let F := fun i : ℕ => (oddBlock c y).filter (((2*i+3)^(e+2)) ∣ ·)
  have hsub : (oddBlock c y).filter (fun n => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p^(e+2) ∣ n)
        ⊆ R.biUnion F := by
    intro n hn
    obtain ⟨hb, p, hp, hp2, hdiv⟩ := Finset.mem_filter.mp hn
    have h1 := (Nat.mem_primeFactors.mp hp).1
    have h2 := h1.odd_of_ne_two hp2
    obtain ⟨j,hj⟩ := h2
    have h3 := h1.two_le
    let i := j-1
    have hid : 2*i+3=p := by dsimp [i]; omega
    have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1
    have hpow := Nat.le_of_dvd (by omega : 0 < n) hdiv
    have hp' := Nat.le_of_dvd (by omega : 0 < n) (Nat.mem_primeFactors.mp hp).2.1
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [hid]; exact ⟨h1,by omega⟩⟩,
      Finset.mem_filter.mpr ⟨hb,by simpa only [hid] using hdiv⟩⟩
  have hcard : qCount c y (e+2) ≤ ∑ i ∈ R, (L/((2*i+3)^(e+2)) + 1) := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun i _ => odd_multiples_le c y L _ hy (by positivity))
  simp only [Finset.sum_add_distrib,Finset.sum_const, smul_eq_mul, mul_one] at hcard
  let g := fun i : ℕ => L / (2*i+3)^(e+2)
  have hdiv (i : ℕ) : (4*(3:ℚ)^e)*(g i : ℚ) ≤ (L:ℚ)/((i+1)*(i+2)) := by
    have hp : 4*(i+1)*(i+2)*3^e ≤ (2*i+3)^(e+2) := by
      rw [pow_add]
      have hbase : 4*(i+1)*(i+2) ≤ (2*i+3)^2 := by nlinarith
      simpa only [Nat.mul_comm ((2*i+3)^2)] using
        Nat.mul_le_mul hbase (Nat.pow_le_pow_left (by omega : 3≤2*i+3) e)
    have hx := Nat.mul_le_mul_left (g i) hp
    have hle := hx.trans (Nat.div_mul_le_self L _)
    rw [le_div_iff₀ (by positivity)]
    suffices (4*3^e*(g i)*((i+1)*(i+2)) : ℕ) ≤ L by exact_mod_cast this
    calc
      _ = g i * (4*(i+1)*(i+2)*3^e) := by ac_rfl
      _ ≤ L := hle
  have hsum := Finset.sum_le_sum (s:=R) (fun i _ => hdiv i)
  rw [←Finset.mul_sum] at hsum
  have hrange := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ :
      R ⊆ Finset.range y) (f:=fun i : ℕ => (L:ℚ)/((i+1)*(i+2))) (by intros; positivity)
  have hrat : ∑ i ∈ Finset.range y, (L:ℚ)/((i+1)*(i+2)) ≤ L := by
    calc
      _ = (L:ℚ) * (∑ i ∈ Finset.range y, (1:ℚ)/((i+1)*(i+2))) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
      _ ≤ _ := by
        rw [reciprocal_sum]
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hh := hsum.trans (hrange.trans hrat)
  have hcard' : (qCount c y (e+2):ℚ) ≤ (∑ i ∈ R, (g i:ℚ)) + R.card := by exact_mod_cast hcard
  change _ * (_ - (R.card:ℚ)) ≤ _
  exact (mul_le_mul_of_nonneg_left (by linarith : (qCount c y (e+2):ℚ)-R.card ≤ ∑ i ∈ R, (g i:ℚ))
    (by positivity)).trans hh

end A355

/- Interval -/
namespace A355

theorem interval_contra {s c y L : ℕ} (hs : 1000 ≤ s) (_hc : c%2=1)
    (hy : y=c+2*L) (hlo : (s+2)^2 ≤ y) (hhi : y ≤ (s+3)^2) (hL : 2*s ≤ L)
    (hcharge : L ≤ 30 + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       25*qCount c y 10 + 30*squareCount c y) : False := by
  have h₂ := q_bound c y L 0 hy
  have h₄ := q_bound c y L 2 hy
  have h₆ := q_bound c y L 4 hy
  have h₁₀ := q_bound c y L 8 hy
  norm_num at h₂ h₄ h₆ h₁₀
  have hr₂ := roots_two hhi
  have hr₄ := roots_four hhi hs
  have hr₆ := roots_six hhi hs
  have hr₁₀ := roots_ten hhi hs
  have hsq := square_interval c y L s hy (by omega) hlo
  have hsq' : 1000*squareCount c y ≤ L+1000 := by
    have h1 := Nat.mul_le_mul_left 1000 hsq
    have h2 := Nat.mul_le_mul_right (L/s) hs
    have h3 := Nat.div_mul_le_self L s
    rw [Nat.mul_comm (L/s) s] at h3
    omega
  have r2 : 3*((roots y 2).card : ℚ) ≤ (s:ℚ)+6 := by exact_mod_cast hr₂
  have r4 : 50*((roots y 4).card : ℚ) ≤ s := by exact_mod_cast hr₄
  have r6 : 160*((roots y 6).card : ℚ) ≤ s := by exact_mod_cast hr₆
  have r10 : 400*((roots y 10).card : ℚ) ≤ s := by exact_mod_cast hr₁₀
  have sq : 1000*(squareCount c y : ℚ) ≤ (L:ℚ)+1000 := by exact_mod_cast hsq'
  have sl : 2*(s:ℚ) ≤ L := by exact_mod_cast hL
  have sb : 1000 ≤ (s:ℚ) := by exact_mod_cast hs
  have ch : (L:ℚ) ≤ 30 + 2*(qCount c y 2:ℚ) + qCount c y 4 + 2*qCount c y 6 +
      25*qCount c y 10 + 30*squareCount c y := by exact_mod_cast hcharge
  linarith only [h₂,h₄,h₆,h₁₀,r2,r4,r6,r10,sq,sl,sb,ch]

theorem interval_contra_small {s c y L : ℕ} (hs : 250 ≤ s) (_hc : c%2=1)
    (hy : y=c+2*L) (hlo : (s+2)^2 ≤ y) (hhi : y ≤ (s+3)^2) (hL : 2*s ≤ L)
    (hcharge : L ≤ 9 + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       4*qCount c y 10 + 9*squareCount c y) : False := by
  have h₂ := q_bound c y L 0 hy
  have h₄ := q_bound c y L 2 hy
  have h₆ := q_bound c y L 4 hy
  have h₁₀ := q_bound c y L 8 hy
  norm_num at h₂ h₄ h₆ h₁₀
  have hr₂ := roots_two hhi
  have hr₄ := roots_four_small hhi hs
  have hr₆ := roots_six_small hhi hs
  have hr₁₀ := roots_ten_small hhi hs
  have hsq := square_interval c y L s hy (by omega) hlo
  have hsq' : 250*squareCount c y ≤ L+250 := by
    have h1 := Nat.mul_le_mul_left 250 hsq
    have h2 := Nat.mul_le_mul_right (L/s) hs
    have h3 := Nat.div_mul_le_self L s
    rw [Nat.mul_comm (L/s) s] at h3
    omega
  have r2 : 3*((roots y 2).card : ℚ) ≤ (s:ℚ)+6 := by exact_mod_cast hr₂
  have r4 : 30*((roots y 4).card : ℚ) ≤ s := by exact_mod_cast hr₄
  have r6 : 76*((roots y 6).card : ℚ) ≤ s := by exact_mod_cast hr₆
  have r10 : 160*((roots y 10).card : ℚ) ≤ s := by exact_mod_cast hr₁₀
  have sq : 250*(squareCount c y : ℚ) ≤ (L:ℚ)+250 := by exact_mod_cast hsq'
  have sl : 2*(s:ℚ) ≤ L := by exact_mod_cast hL
  have sb : 250 ≤ (s:ℚ) := by exact_mod_cast hs
  have ch : (L:ℚ) ≤ 9 + 2*(qCount c y 2:ℚ) + qCount c y 4 + 2*qCount c y 6 +
      4*qCount c y 10 + 9*squareCount c y := by exact_mod_cast hcharge
  linarith only [h₂,h₄,h₆,h₁₀,r2,r4,r6,r10,sq,sl,sb,ch]

end A355

/- Bootstrap355 -/
namespace A355
noncomputable section
open Finset OMA.S_oeis_a355269

def seenEven (t : ℕ) : Finset ℕ := ((range (t+1)).filter (fun i => Even (b i))).image b

theorem seenEven_card (t : ℕ) : (seenEven t).card = ∑ i ∈ range (t+1), evenBit (b i) := by
  rw [seenEven, card_image_of_injective _ s_inj]
  simp [evenBit, sum_boole]

theorem square_root (x : ℕ) (h : IsSquare x) : x.sqrt*x.sqrt=x := by
  obtain ⟨r,rfl⟩ := h
  simp [Nat.sqrt_eq]

theorem even_budget (t s : ℕ) (h : Hyp)
    (bounded : ∀ i ≤ t, ¬ Even (b i) → b i < (s+2)^2) :
    (seenEven t).card ≤ 2*(s+2) := by
  classical
  have hh := evens_le_squares h t
  let I := (range (t+1)).filter (fun i => ¬ Even (b i) ∧ IsSquare (b i))
  have cnt : (∑ i ∈ range (t+1), oddSquare (b i)) = I.card := by simp [I,oddSquare,sum_boole]
  have le := card_le_card_of_injOn (s:=I) (t:=range (s+2)) (fun i => (b i).sqrt) ?_ ?_
  · rw [seenEven_card]
    rw [cnt] at hh
    simp only [card_range] at le
    omega
  · intro i hi
    obtain ⟨hi,ho,hs⟩ := mem_filter.mp hi
    have ht := mem_range.mp hi
    exact mem_range.mpr (Nat.sqrt_lt'.mpr (bounded i (by omega) ho))
  · intro i hi j hj eq
    obtain ⟨_,_,hi⟩ := mem_filter.mp hi
    obtain ⟨_,_,hj⟩ := mem_filter.mp hj
    apply s_inj
    change (b i).sqrt=(b j).sqrt at eq
    calc b i = (b i).sqrt*(b i).sqrt := (square_root _ hi).symm
         _ = (b j).sqrt*(b j).sqrt := by rw [eq]
         _ = b j := square_root _ hj

theorem even_bound (i K N : ℕ) (prof : profile N K) (hb : (oddFactors (b i).divisors.card).card ≤ K)
    (he : Even (b (i+1))) : b (i+1) ≤ 2*N*((seenEven i).card+1) := by
  classical
  have hd : (b i).divisors.card ≠ 0 := (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (s_pos i).ne'⟩).ne'
  have hodd := odd_count_of_square (s_pos i).ne' (needs_square he)
  have found (k : ℕ) : ∃ j < N, (N*k+1+j).Coprime (b i).divisors.card := by
    simpa using gap (start:=N*k+1) (stride:=1) hd prof hb (by simp) (fun _ _ H => hodd H.1)
  choose off ho hc using found
  let E := (seenEven i).card
  by_contra! hlarge
  have hh := card_le_card_of_injOn (s:=range (E+1)) (t:=seenEven i)
    (fun k => 2*(N*k+1+off k)) ?_ ?_
  · simp [E] at hh
  · intro k hk
    have hk' := mem_range.mp hk
    have hU : N*k+1+off k ≤ N*(E+1) := by
      have hh := Nat.mul_le_mul_left N (show k+1 ≤ E+1 by omega)
      have ho' := ho k
      rw [Nat.mul_add] at hh
      omega
    have hdvd : Nat.Coprime 2 (b i).divisors.card := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
    have hcop := (Nat.coprime_mul_iff_left).mpr ⟨hdvd,hc k⟩
    have hm : 2*(N*k+1+off k) ∈ terms i := by
      by_contra unm
      have he' := s_le (by positivity) unm hcop
      change b (i+1) ≤ _ at he'
      dsimp [E] at hU
      nlinarith
    obtain ⟨l,hl,hl'⟩ := mem_terms.mp hm
    change b l = _ at hl'
    apply mem_image.mpr
    exact ⟨l,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [hl']; exact even_two_mul _⟩,hl'⟩
  · intro k _ l _ eq
    change 2*(N*k+1+off k)=2*(N*l+1+off l) at eq
    have aux (a b : ℕ) (hlt : a < b) : N*a+1+off a < N*b+1+off b := by
      have hb' := Nat.mul_le_mul_left N (show a+1 ≤ b by omega)
      rw [Nat.mul_add] at hb'
      have ho' := ho a
      omega
    rcases lt_trichotomy k l with h | h | h
    · have := aux _ _ h; omega
    · exact h
    · have := aux _ _ h; omega

theorem within_limit (s T : ℕ) (hs : s ≤ 1255515) (h : Hyp)
    (lim : ∀ i ≤ T, ¬ Even (b i) → b i < (s+2)^2) :
    ∀ i ≤ T, b i ≤ 3200000000000 := by
  intro i hi
  induction i with
  | zero => simp [b,s_zero]
  | succ i ih =>
    by_cases he : Even (b (i+1))
    · have hi' := ih (by omega)
      have hdiv := divisor_count_bound (B:=2000000) (n:=b i) (by omega)
      have hK := count_odd_factors (d := (b i).divisors.card) (by omega)
      have hv := even_bound i 6 30 (by unfold profile; decide) hK he
      have hc := even_budget i s h (fun k hk => lim k (by omega))
      omega
    · have hh := lim _ hi he
      have hb := Nat.pow_le_pow_left hs 2
      nlinarith

end
end A355

/- Record355 -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

def oddRank (x : ℕ) : ℕ := if Even x then 0 else (x+1)/2

def record : ℕ → ℕ
  | 0 => 1
  | t+1 => max (record t) (oddRank (b (t+1)))

theorem rank_le {i t : ℕ} (hi : i ≤ t) : oddRank (b i) ≤ record t := by
  induction t with
  | zero =>
    have hz : i=0 := by omega
    subst i
    decide
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hi with h|rfl
    · exact (ih h).trans (le_max_left ..)
    · exact le_max_right ..

def Clean (t : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ record t → ∃ i ≤ t, b i = 2*k-1

theorem first_clean : Clean 0 := by
  intro k hk hl
  change k ≤ 1 at hl
  have : k=1 := by omega
  exact ⟨0,le_rfl, by simp [this,b,s_zero]⟩

theorem dpos (i : ℕ) : (b i).divisors.card ≠ 0 :=
  (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (s_pos i).ne'⟩).ne'

theorem odd_rank_growth (i N K : ℕ) (prof : profile N K)
    (hb : (oddFactors (b i).divisors.card).card ≤ K) :
    record (i+1) ≤ record i + N := by
  let r := record i
  have hc : ∀ p ∈ oddFactors (b i).divisors.card, p.Coprime 2 := by
    intro p hp
    obtain ⟨hp',hn⟩ := oddFactors_prime hp
    exact Nat.coprime_primes hp' Nat.prime_two |>.2 hn
  obtain ⟨u,hu,hg⟩ := gap (start:=2*r+1) (stride:=2) (dpos i) prof hb hc (by omega)
  have hu' : 2*r+1+2*u ∉ terms i := by
    intro h
    obtain ⟨j,hj,hj'⟩ := mem_terms.mp h
    change b j = _ at hj'
    have hR := rank_le hj
    unfold oddRank at hR
    rw [hj',if_neg (by rw [even_iff_two_dvd]; omega)] at hR
    change _ ≤ r at hR
    omega
  have hle := s_le (by positivity) hu' hg
  change b (i+1) ≤ _ at hle
  change max r (oddRank (b (i+1))) ≤ r+N
  simp only [max_le_iff, Nat.le_add_right, true_and,oddRank]
  split <;> omega

theorem still_on_hole (i : ℕ) (hn : ¬Clean i)
    (hb : (oddFactors (b i).divisors.card).card = 0) : record (i+1) = record i := by
  unfold Clean at hn
  push Not at hn
  obtain ⟨k,hk,hR,hm⟩ := hn
  have hfree : 2*k-1 ∉ terms i := by
    rintro hh
    obtain ⟨j,hj,he⟩ := mem_terms.mp hh
    exact hm j hj he
  have hcop : (2*k-1).Coprime (b i).divisors.card := by
    by_contra h
    obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hne : p≠2 := by rintro rfl; omega
    have hmem : p ∈ oddFactors (b i).divisors.card := mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,h2,dpos i⟩⟩
    have hpos := card_pos.mpr ⟨p,hmem⟩
    omega
  have hl := s_le (by omega) hfree hcop
  change b (i+1) ≤ _ at hl
  change max (record i) (oddRank (b (i+1))) = record i
  apply max_eq_left
  unfold oddRank
  split <;> omega

end
end A355

/- Charge355 -/
namespace A355
open Finset OMA.S_oeis_a355269
noncomputable section

def hit (x k : ℕ) : Prop := ∃ p ∈ x.primeFactors, p ≠ 2 ∧ p^k ∣ x

def weight (J x : ℕ) : ℕ := by
  classical exact if Even x then 0 else
    (if hit x 2 then 2 else 0) + (if hit x 4 then 1 else 0) +
    (if hit x 6 then 2 else 0) + (if hit x 10 then J-5 else 0) +
    (if IsSquare x then J else 0)

def debt (J i : ℕ) : ℕ := if Even (b i) then J else 0

theorem hit_down {x k l : ℕ} (h : hit x k) (hk : l ≤ k) : hit x l := by
  obtain ⟨p,hp,hn,hv⟩ := h
  exact ⟨p,hp,hn,(pow_dvd_pow p hk).trans hv⟩

theorem no_power {x k : ℕ} (hx : ¬Even x) (h : ¬hit x k) :
    ∀ p ∈ x.primeFactors, ¬p^k ∣ x := by
  intro p hp hv
  refine h ⟨p,hp,?_,hv⟩
  intro eq
  subst p
  exact hx (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

theorem step_charge (i J K : ℕ) (hJ : 5 ≤ J) (prof : profile J K) (h : Hyp)
    (hu : (oddFactors (b i).divisors.card).card ≤ K) (dirty : ¬ Clean i) :
    record (i+1) + debt J (i+1) ≤ record i + debt J i + weight J (b i) := by
  classical
  have maxStep := odd_rank_growth i J K prof hu
  by_cases next : Even (b (i+1))
  · have eq : record (i+1) = record i := by simp [record,oddRank,next]
    rw [eq]
    have hs := needs_square next
    by_cases cur : Even (b i) <;> simp [debt,weight,next,cur,hs] <;> omega
  · by_cases cur : Even (b i)
    · simpa [debt,next,cur,weight] using maxStep
    have hns : ¬IsSquare (b i) := fun e => next (h.1 i e)
    simp only [debt,if_neg next,if_neg cur,add_zero,weight,if_neg hns]
    have bound {k C : ℕ} (hs : (k,C) ∈ ([(2,0),(4,1),(6,2),(10,3)] : List (ℕ × ℕ)))
        (nh : ¬hit (b i) k) : (oddFactors (b i).divisors.card).card ≤ C :=
      count_threshold (s_pos i).ne' hs (no_power cur nh)
    by_cases h10 : hit (b i) 10
    · have h2 := hit_down h10 (by decide : 2 ≤ 10)
      have h4 := hit_down h10 (by decide : 4 ≤ 10)
      have h6 := hit_down h10 (by decide : 6 ≤ 10)
      simp only [if_pos h10,if_pos h2,if_pos h4,if_pos h6]
      omega
    · simp only [if_neg h10,add_zero]
      by_cases h6 : hit (b i) 6
      · have max5 := odd_rank_growth i 5 3 (by unfold profile; decide) (bound (by decide) h10)
        simp [h6,hit_down h6 (by decide : 4 ≤ 6),hit_down h6 (by decide : 2 ≤ 6)]
        omega
      · simp only [if_neg h6,add_zero]
        by_cases h4 : hit (b i) 4
        · have max3 := odd_rank_growth i 3 2 (by unfold profile; decide) (bound (by decide) h6)
          simp [h4,hit_down h4 (by decide : 2 ≤ 4)]
          omega
        · simp only [if_neg h4,add_zero]
          by_cases h2 : hit (b i) 2
          · simpa [h2] using odd_rank_growth i 2 1 (by unfold profile; decide) (bound (by decide) h4)
          · have hz := bound (C:=0) (by decide) h2
            simp [h2,still_on_hole i dirty (by omega)]

end
end A355

/- Window355 -/
open OMA.S_oeis_a355269 Finset

namespace A355
noncomputable section

theorem charge_interval (i t J K : ℕ) (hJ : 5 ≤ J) (prof : profile J K) (h : Hyp) (hit' : i ≤ t)
    (fac : ∀ k, i ≤ k → k < t → (oddFactors (b k).divisors.card).card ≤ K)
    (hc : ∀ k, i ≤ k → k < t → ¬ Clean k) :
    record t + debt J t ≤ record i + debt J i + ∑ k ∈ Ico i t, weight J (b k) := by
  induction t,hit' using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have here := step_charge t J K hJ prof h (fac _ ht (by omega)) (hc _ ht (by omega))
    have before := ih (fun k hk hl => fac k hk (by omega)) (fun k hk hl => hc k hk (by omega))
    rw [sum_Ico_succ_top ht]
    omega

theorem block_weight (J c y : ℕ) :
    ∑ x ∈ oddBlock c y, weight J x =
      2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 + (J-5)*qCount c y 10 + J*squareCount c y := by
  classical
  have hh : ∀ x ∈ oddBlock c y, ¬Even x := by
    intro x hx he
    have hm := (mem_filter.mp hx).2
    change x%2=1 at hm
    have := he.two_dvd
    omega
  have expand : (∑ x ∈ oddBlock c y, weight J x) =
      ∑ x ∈ oddBlock c y, ((if hit x 2 then 2 else 0) + (if hit x 4 then 1 else 0) +
        (if hit x 6 then 2 else 0) + (if hit x 10 then J-5 else 0) + (if IsSquare x then J else 0)) :=
    sum_congr rfl (fun x hx => by simp [weight,hh x hx])
  rw [expand]
  simp only [Finset.sum_add_distrib]
  simp [Finset.sum_boole, Finset.sum_ite, hit, qCount, squareCount, mul_comm]

theorem total_weight_le {i t c y : ℕ} (J : ℕ)
    (hv : ∀ k, i ≤ k → k < t → ¬ Even (b k) → b k ∈ oddBlock c y) :
    ∑ k ∈ Ico i t, weight J (b k) ≤ ∑ x ∈ oddBlock c y, weight J x := by
  classical
  let F := (Ico i t).filter fun k => ¬Even (b k)
  have filt : (∑ k ∈ Ico i t, weight J (b k)) = ∑ k ∈ F, weight J (b k) := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk hn
    have he : Even (b k) := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hk,h⟩)
    simp [weight,he]
  have hi : (F.image b) ⊆ oddBlock c y := by
    rintro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,he⟩ := mem_filter.mp hk
    exact hv k (mem_Ico.mp hr).1 (mem_Ico.mp hr).2 he
  rw [filt, ← sum_image s_inj.injOn]
  exact sum_le_sum_of_subset hi

end
end A355

/- Tiny355 -/
namespace A355
def tinyRoots (s h : Nat) := (Finset.range (s+2)).filter
  (fun i => (2*i+3).Prime ∧ (2*i+3)^h ≤ s+3)
theorem tiny_cap {s y U h : ℕ} (hy : y ≤ (s+3)^2) (hs : s ≤ U) (hh : 0 < h) :
    (roots y (2*h)).card ≤ (tinyRoots U h).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,prime,hp⟩ := Finset.mem_filter.mp hi
  have hb : (2*i+3)^h ≤ s+3 := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    rw [Nat.mul_comm 2 h,pow_mul] at hp
    exact hp.trans hy
  have hfirst := Nat.pow_le_pow_right (by omega : 0 < 2*i+3) (show 1 ≤ h by omega)
  rw [pow_one] at hfirst
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime,by omega⟩

private theorem tiny_aggregate {s y : ℕ} (hy : y ≤ (s+3)^2) (hs : 67 ≤ s) (he : s < 250)
    (ho : Odd s) :
    (324*67)*(10+2*(roots y 2).card + (roots y 4).card + 2*(roots y 6).card) <
      2*s*(151*67-1620) := by
  obtain ⟨k,hk⟩ := ho
  have aux (u : ℕ) (hu : s ≤ u) :
      2*(roots y 2).card + (roots y 4).card + 2*(roots y 6).card ≤
      2*(tinyRoots u 1).card + (tinyRoots u 2).card + 2*(tinyRoots u 3).card := by
    have a:=tiny_cap (h:=1) hy hu (by decide)
    have b:=tiny_cap (h:=2) hy hu (by decide)
    have c:=tiny_cap (h:=3) hy hu (by decide)
    norm_num at a b c
    omega
  by_cases h67 : s ≤ 67
  · have num : 2*(tinyRoots 67 1).card + (tinyRoots 67 2).card + 2*(tinyRoots 67 3).card = 41 := by decide +kernel
    have h := aux 67 h67
    rw [num] at h
    omega
  by_cases h69 : s ≤ 69
  · have num : 2*(tinyRoots 69 1).card + (tinyRoots 69 2).card + 2*(tinyRoots 69 3).card = 43 := by decide +kernel
    have h := aux 69 h69
    rw [num] at h
    omega
  by_cases h75 : s ≤ 75
  · have num : 2*(tinyRoots 75 1).card + (tinyRoots 75 2).card + 2*(tinyRoots 75 3).card = 45 := by decide +kernel
    have h := aux 75 h75
    rw [num] at h
    omega
  by_cases h85 : s ≤ 85
  · have num : 2*(tinyRoots 85 1).card + (tinyRoots 85 2).card + 2*(tinyRoots 85 3).card = 49 := by decide +kernel
    have h := aux 85 h85
    rw [num] at h
    omega
  by_cases h103 : s ≤ 103
  · have num : 2*(tinyRoots 103 1).card + (tinyRoots 103 2).card + 2*(tinyRoots 103 3).card = 57 := by decide +kernel
    have h := aux 103 h103
    rw [num] at h
    omega
  by_cases h135 : s ≤ 135
  · have num : 2*(tinyRoots 135 1).card + (tinyRoots 135 2).card + 2*(tinyRoots 135 3).card = 72 := by decide +kernel
    have h := aux 135 h135
    rw [num] at h
    omega
  by_cases h195 : s ≤ 195
  · have num : 2*(tinyRoots 195 1).card + (tinyRoots 195 2).card + 2*(tinyRoots 195 3).card = 97 := by decide +kernel
    have h := aux 195 h195
    rw [num] at h
    omega
  by_cases h249 : s ≤ 249
  · have num : 2*(tinyRoots 249 1).card + (tinyRoots 249 2).card + 2*(tinyRoots 249 3).card = 115 := by decide +kernel
    have h := aux 249 h249
    rw [num] at h
    omega
  omega

theorem interval_contra_tiny {s c y L : ℕ} (hs : 67 ≤ s) (he : s < 250) (ho : Odd s)
    (hy : y=c+2*L) (hlo : (s+2)^2 ≤ y) (hhi : y ≤ (s+3)^2) (hL : 2*s ≤ L)
    (charge : L ≤ 5 + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 + 5*squareCount c y) : False := by
  have h₂ := q_bound c y L 0 hy
  have h₄ := q_bound c y L 2 hy
  have h₆ := q_bound c y L 4 hy
  norm_num at h₂ h₄ h₆
  have sq := square_interval c y L s hy (by omega) hlo
  have sub := Nat.mul_le_mul_right (L/s) hs
  have le := Nat.div_mul_le_self L s
  rw [Nat.mul_comm (L/s) s] at le
  have hsq : 67*squareCount c y ≤ L+67 := by omega
  have bs : 67*(squareCount c y:ℚ) ≤ L+67 := by exact_mod_cast hsq
  have hc : (L:ℚ) ≤ 5 + 2*(qCount c y 2:ℚ) + qCount c y 4 + 2*qCount c y 6 + 5*squareCount c y := by exact_mod_cast charge
  have sl : 2*(s:ℚ) ≤ L := by exact_mod_cast hL
  have num := tiny_aggregate hhi hs he ho
  norm_num at num
  have lim : 21708*(10+2*((roots y 2).card:ℚ) + (roots y 4).card + 2*(roots y 6).card) < 2*(s:ℚ)*8497 := by
    exact_mod_cast num
  linarith only [h₂,h₄,h₆,bs,hc,sl,lim]

open Finset
theorem count_three_factors {d : ℕ} (hd : d < 1155) : (oddFactors d).card ≤ 3 := by
  classical
  by_cases hz : d = 0
  · simp [hz, oddFactors]
  have smallBound : ∀ I ∈ smallPrimes.powerset, 1155 ≤ (∏ p ∈ I, p) * 19^(4-I.card) := by
    decide +kernel
  let I := (oddFactors d) ∩ smallPrimes
  let J := (oddFactors d) \ smallPrimes
  have hI : I ⊆ smallPrimes := inter_subset_right
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro p hp hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hp).2
  have eql : I ∪ J = oddFactors d := by ext p; simp [I, J]; tauto
  have hcard : (oddFactors d).card = I.card + J.card := by rw [←eql,card_union_of_disjoint hIJ]
  by_contra! hc
  have hpow : 19^(4-I.card) ≤ 19^J.card := Nat.pow_le_pow_right (by decide) (by omega)
  have hJ : 19^J.card ≤ ∏ p ∈ J,p := by
    calc
      _ = ∏ _p ∈ J,19 := by simp
      _ ≤ _ := prod_le_prod' (fun p hp => largeFactor (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2)
  have hDv : (∏ p ∈ oddFactors d, p) ∣ d := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (erase_subset ..)) (Nat.prod_primeFactors_dvd d)
  have leD := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hDv
  rw [←eql,prod_union hIJ] at leD
  have hlow := smallBound I (mem_powerset.mpr hI)
  exact (not_le_of_gt hd) (hlow.trans ((Nat.mul_le_mul_left _ (hpow.trans hJ)).trans leD))

end A355

/- OrderShort -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

theorem record_pos (t : ℕ) : 1 ≤ record t := (rank_le (i:=0) (Nat.zero_le t) : _)

theorem record_at (t : ℕ) : ∃ i ≤ t, oddRank (b i) = record t := by
  induction t with
  | zero => exact ⟨0,le_rfl,by decide⟩
  | succ t ih =>
    rcases le_total (record t) (oddRank (b (t+1))) with h|h
    · exact ⟨_,le_rfl,(max_eq_right h).symm⟩
    · obtain ⟨i,hi,he⟩ := ih
      exact ⟨i,by omega,he.trans (max_eq_left h).symm⟩

theorem last_clean (t : ℕ) : ∃ g ≤ t, Clean g ∧ ∀ k, g < k → k ≤ t → ¬ Clean k := by
  induction t with
  | zero => exact ⟨0,le_rfl,first_clean,by omega⟩
  | succ t ih =>
    by_cases hh : Clean (t+1)
    · exact ⟨_,le_rfl,hh,by omega⟩
    · obtain ⟨g,hg,hc,hm⟩ := ih
      exact ⟨g,by omega,hc,fun k hk hl => by rcases Nat.le_succ_iff.mp hl with hh'|rfl; exact hm _ hk hh'; exact hh⟩

theorem cannot_overtake {s T J K : ℕ} (hs : 67 ≤ s) (hsodd : Odd s)
    (hJ : 5 ≤ J) (hJ' : J ≤ 30) (prof : profile J K) (h : Hyp)
    (hi : (s+2)^2 ≤ b T) (hoT : ¬Even (b T))
    (hpre : ∀ k < T, ¬Even (b k) → b k < (s+2)^2)
    (hh : ∀ k ≤ T, b k ≠ s^2)
    (fac : ∀ k < T, (oddFactors (b k).divisors.card).card ≤ K)
    (exclude : ∀ c y L : ℕ, c%2=1 → y=c+2*L → (s+2)^2≤y → y≤(s+3)^2 →
       2*s≤L → L ≤ J + 2*qCount c y 2 + qCount c y 4 + 2*qCount c y 6 +
       (J-5)*qCount c y 10 + J*squareCount c y → False) : False := by
  have max_earlier (i : ℕ) (ht : i < T) : 2*record i-1 < (s+2)^2 := by
    obtain ⟨j,hj,hrec⟩ := record_at i
    have hp := record_pos i
    by_cases he : Even (b j)
    · simp [oddRank,he] at hrec; omega
    · simp [oddRank,he] at hrec
      have hodd : ¬2 ∣ b j := fun h => he (even_iff_two_dvd.mpr h)
      have hb := hpre j (by omega) he
      omega
  have htpos : 0 < T := by
    by_contra! hh'
    obtain rfl : T=0 := by omega
    change _ ≤ 1 at hi
    nlinarith
  have heT : 2*record T-1 = b T := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hr := max_earlier m (by omega)
    have hp := record_pos m
    change (s+2)^2 ≤ b (m+1) at hi
    have hodd : (b (m+1))%2=1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hoT)
    rw [record,oddRank,if_neg hoT]
    change 2*max (record m) ((b (m+1)+1)/2)-1 = b (m+1)
    omega
  have hupp : b T ≤ (s+3)^2 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero htpos.ne'
    have hr := max_earlier m (by omega)
    have hg := odd_rank_growth m J K prof (fac m (by omega))
    have hp := record_pos m
    change 2*record (m+1)-1=b (m+1) at heT
    change b (m+1) ≤ (s+3)^2
    have hp' := record_pos (m+1)
    have pre : 2*record m < (s+2)^2+1 := by omega
    have endv : b (m+1)+1=2*record (m+1) := by omega
    have bound : b (m+1) ≤ (s+2)^2 + 2*J := by omega
    nlinarith only [bound,hs,hJ']
  obtain ⟨g,hg,clean,last⟩ := last_clean T
  let c := 2*record g-1
  have cg : c%2=1 := by dsimp [c]; have := record_pos g; omega
  have hsq : ¬Even (s^2) := Nat.not_even_iff_odd.mpr hsodd.pow
  have hsqmod : ¬2 ∣ s^2 := fun h => hsq (even_iff_two_dvd.mpr h)
  have clow : c < s^2 := by
    by_contra! bad
    have hhpos : 0 < s^2 := by positivity
    have hr := record_pos g
    obtain ⟨i,he,hi'⟩ := clean ((s^2+1)/2) (by omega) (by dsimp [c] at bad; omega)
    exact hh i (by omega) (hi'.trans (by omega))
  have glt : g < T := by
    by_contra! bad
    have gt : g=T := by omega
    dsimp [c] at clow
    rw [gt,heT] at clow
    nlinarith
  have dirty := last (g+1) (by omega) (by omega)
  have go : ¬Even (b (g+1)) := by
    intro even
    apply dirty
    intro k hk hr
    simp [record,oddRank,even] at hr
    obtain ⟨i,hi',he⟩ := clean k hk hr
    exact ⟨i,by omega,he⟩
  have inwin : ∀ i, g+1 ≤ i → i < T → ¬Even (b i) → b i ∈ oddBlock c (b T) := by
    intro i hi' hit odd
    have hmod : ¬2 ∣ b i := fun h => odd (even_iff_two_dvd.mpr h)
    have hlt := hpre i hit odd
    have hpos := s_pos i
    change 0 < b i at hpos
    have hgt : c < b i := by
      by_contra! bad
      obtain ⟨k,hk,he⟩ := clean ((b i+1)/2) (by omega) (by dsimp [c] at bad; omega)
      have eq : k=i := s_inj (he.trans (by omega) : b k = b i)
      omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt,by omega⟩,by omega⟩
  have acc := charge_interval (g+1) T J K hJ prof h (by omega)
    (fun k _ hk => fac k hk) (fun k hk ht => last k (by omega) (by omega))
  have first := odd_rank_growth g J K prof (fac _ glt)
  have cost := total_weight_le J inwin
  rw [block_weight] at cost
  simp [debt,go,hoT] at acc
  let L := record T - record g
  have hrT := record_pos T
  have hrg := record_pos g
  have xy : b T = c + 2*L := by
    dsimp [L,c]
    dsimp [c] at clow
    have := Nat.pow_le_pow_left (show s ≤ s+2 by omega) 2
    omega
  apply exclude c (b T) L cg xy hi hupp
  · nlinarith
  · dsimp [L]; omega

end
end A355

/- SeparateShort -/
namespace A355
open OMA.S_oeis_a355269
noncomputable section

theorem no_first_crossing {s T : ℕ} (hs : 67 ≤ s) (hcap : s ≤ 1255515) (ho : Odd s) (h : Hyp)
    (hi : (s+2)^2 ≤ b T) (hT : ¬ Even (b T))
    (prior : ∀ k < T, ¬ Even (b k) → b k < (s+2)^2)
    (hole : ∀ k ≤ T, b k ≠ s^2) : False := by
  have bnd (i : ℕ) (hti : i < T) : b i ≤ 3200000000000 :=
    within_limit s i hcap h (fun k hk => prior k (by omega)) i le_rfl
  have bigfac (k : ℕ) (hk : k < T) : (oddFactors (b k).divisors.card).card ≤ 6 := by
    have hl := bnd k hk
    have hd := divisor_count_bound (n:=b k) (B:=2000000) (by omega)
    exact count_odd_factors (by omega)
  by_cases middle : 250 ≤ s
  · by_cases large : 1000 ≤ s
    · exact cannot_overtake hs ho (J:=30) (K:=6) (by decide) (by decide) (by unfold profile; decide)
        h hi hT prior hole bigfac (fun _ _ _ => interval_contra large)
    · have smallfac (k : ℕ) (hk : k < T) : (oddFactors (b k).divisors.card).card ≤ 4 := by
        have smallValue : b k ≤ 4000000 := by
          by_cases he : Even (b k)
          · cases k with
            | zero => decide
            | succ k =>
              have he' := even_bound k 6 30 (by unfold profile; decide) (bigfac k (by omega)) he
              have hec := even_budget k s h (fun j hj => prior j (by omega))
              omega
          · have hv := prior k hk he
            have hsq := Nat.pow_le_pow_left (show s+2 ≤ 1002 by omega) 2
            omega
        have hd := divisor_count_bound (n:=b k) (B:=2000) (by omega)
        exact count_four_factors (by omega)
      exact cannot_overtake hs ho (J:=9) (K:=4) (by decide) (by decide) (by unfold profile; decide)
        h hi hT prior hole smallfac (fun _ _ _ => interval_contra_small middle)
  · have tinyfac (k : ℕ) (hk : k < T) : (oddFactors (b k).divisors.card).card ≤ 3 := by
      have sv : b k ≤ 253*253 := by
        by_cases he : Even (b k)
        · cases k with
          | zero => decide
          | succ k =>
            have he' := even_bound k 6 30 (by unfold profile; decide) (bigfac k (by omega)) he
            have hec := even_budget k s h (fun j hj => prior j (by omega))
            omega
        · have hv := prior k hk he
          have hsq := Nat.pow_le_pow_left (show s+2 ≤ 253 by omega) 2
          omega
      have hd := divisor_count_bound sv
      exact count_three_factors (by omega)
    apply cannot_overtake hs ho (J:=5) (K:=3) (by decide) (by decide) (by unfold profile; decide)
      h hi hT prior hole tinyfac
    intro c y L _ hy hlo hhi hL ch
    apply interval_contra_tiny hs (by omega) ho hy hlo hhi hL
    simpa using ch

theorem large_separated {s r i j : ℕ} (hs : 67 ≤ s) (hcap : s ≤ 1255515)
    (ho : Odd s) (hr : Odd r) (hlt : s < r) (h : Hyp)
    (hi : b i = s^2) (hj : b j = r^2) : i < j := by
  classical
  by_contra! wrong
  have hgap : s+2 ≤ r := by obtain ⟨u,hu⟩:=ho; obtain ⟨v,hv⟩:=hr; omega
  have hsq := Nat.pow_le_pow_left hgap 2
  let P := fun k => ¬ Even (b k) ∧ (s+2)^2 ≤ b k
  have hjP : P j := by
    change ¬Even (b j) ∧ (s+2)^2 ≤ b j
    rw [hj]
    exact ⟨Nat.not_even_iff_odd.mpr hr.pow,hsq⟩
  have existsP : ∃k,P k := ⟨j,hjP⟩
  let T := Nat.find existsP
  have ht : P T := Nat.find_spec existsP
  have htj : T ≤ j := Nat.find_min' existsP hjP
  apply no_first_crossing hs hcap ho h ht.2 ht.1
  · intro k hk hn
    have := Nat.find_min existsP hk
    exact lt_of_not_ge (fun he => this ⟨hn,he⟩)
  · intro k hk he
    have eq : k=i := s_inj (he.trans hi.symm)
    obtain rfl : k=T := by omega
    have hb := ht.2
    rw [he] at hb
    nlinarith

end
end A355

/- EventOrder355 -/
namespace A355
open OMA.S_oeis_a355269
noncomputable section

def covers : Prop := ∀ v : ℕ, 0 < v → ∃ n : ℕ, b n = v

def idx (v : ℕ) : ℕ := by
  classical exact if hv : ∃ n, b n=v then Nat.find hv else 0

theorem at_idx {v : ℕ} (cov : covers) (hp : 0 < v) : b (idx v)=v := by
  classical
  simp only [idx,dif_pos (cov _ hp)]
  exact Nat.find_spec (cov _ hp)

theorem idx_of {i v : ℕ} (e : b i=v) : idx v=i := by
  classical
  have h : ∃ n,b n = v := ⟨i,e⟩
  exact s_inj ((show b (idx v)=v by simp only [idx,dif_pos h]; exact Nat.find_spec h).trans e.symm)

def separated : Prop := ∀ s r i j : ℕ, Odd s → s ≤ 1255515 → Odd r → s < r →
    b i=s^2 → b j=r^2 → i < j

theorem idx_step (so : separated) (cov : covers) {u : ℕ} (hu : Odd u) (cap : u ≤ 1255515) :
    idx (u^2) < idx ((u+2)^2) := by
  have hu' : 0 < u := by obtain ⟨k,hk⟩:=hu; omega
  exact so u (u+2) _ _ hu cap (hu.add_even (by decide)) (by omega)
    (at_idx cov (by positivity)) (at_idx cov (by positivity))

theorem between_sq (so : separated) (cov : covers) {u j : ℕ} (hu : Odd u) (cap : u+2 ≤ 1255515)
    (hl : idx (u^2) < j) (hr : j < idx ((u+2)^2)) (hs : IsSquare (b j)) :
    Even (b j) := by
  by_contra hodd
  obtain ⟨r,hv⟩ := hs
  have hr0 : Odd r := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact hodd (hv ▸ he.mul_right _)
  have hrv : b j = r^2 := by simpa [pow_two] using hv
  have h0 : 0 < u := by obtain ⟨k,hk⟩:=hu; omega
  rcases lt_trichotomy r u with h|he|h
  · have hlt := so r u j _ hr0 (by omega) hu h hrv (at_idx cov (by positivity))
    omega
  · subst r
    have := idx_of hrv
    omega
  · have hle : u+2 ≤ r := by obtain ⟨a,ha⟩:=hu; obtain ⟨c,hc⟩:=hr0; omega
    rcases lt_or_eq_of_le hle with hl'|eq
    · have hlt := so (u+2) r _ j (hu.add_even (by decide)) cap hr0 hl' (at_idx cov (by positivity)) hrv
      omega
    · subst r
      have := idx_of hrv
      omega

theorem after_nonsquare (so : separated) (cov : covers) {u i : ℕ} (hu : Odd u) (cap : u+2 ≤ 1255515)
    (hl : idx (u^2) ≤ i) (hr : i < idx ((u+2)^2)) (he : Even (b (i+1)))
    (hn : ¬ IsSquare (b (i+1))) :
    i+1 < idx ((u+2)^2) ∧ ∀ k, i+1 < k → k ≤ idx ((u+2)^2) → ¬ Even (b k) := by
  have atnext : b (idx ((u+2)^2))=(u+2)^2 := at_idx cov (by positivity)
  have hlt : i+1 < idx ((u+2)^2) := by
    by_contra! hh
    have eq : i+1=idx ((u+2)^2) := by omega
    exact hn ⟨u+2, by rw [eq,atnext,pow_two]⟩
  refine ⟨hlt,?_⟩
  intro k hk hk' even
  have aux : ∀ d, i+1+(d+1) ≤ idx ((u+2)^2) → ¬ Even (b (i+1+(d+1))) := by
    intro d
    induction d with
    | zero => intro _ he'; exact hn (needs_square he')
    | succ d ih =>
      intro hcap he'
      have hs : IsSquare (b (i+1+(d+1))) := needs_square he'
      exact ih (by omega) (between_sq so cov hu cap (by omega) (by omega) hs)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show i+2 ≤ k by omega)
  apply aux d (by omega)
  rwa [show i+1+(d+1)=k by omega]

end
end A355

/- EventTerms355 -/
namespace A355
open OMA.S_oeis_a355269 Finset
noncomputable section

def usedAt (n : ℕ) : Set ℕ := {z | 0 < z ∧ ∃ i ≤ n, b i=2*z}

theorem usedAt_zero : usedAt 0 = ∅ := by
  ext z
  simp [usedAt,b,s_zero]
  omega

theorem usedAt_succ {i z : ℕ} (hz : 0 < z) (he : b (i+1)=2*z) : usedAt (i+1)=insert z (usedAt i) := by
  ext x
  simp only [usedAt, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨hx,k,hk,hk'⟩
    rcases Nat.le_succ_iff.mp hk with h'|rfl
    · exact Or.inr ⟨hx,k,h',hk'⟩
    · left
      have eq : 2*x=2*z := hk'.symm.trans he
      omega
  · rintro (rfl|⟨hx,k,hk,e⟩)
    · exact ⟨hz,i+1,le_rfl,he⟩
    · exact ⟨hx,k,by omega,e⟩

theorem usedAt_between {i j : ℕ} (h : i ≤ j) (none : ∀ k, i < k → k≤j → ¬ Even (b k)) :
    usedAt j = usedAt i := by
  ext z
  constructor
  · rintro ⟨hz,k,hk,he⟩
    refine ⟨hz,k,?_,he⟩
    by_contra! lt
    exact none k lt hk (he ▸ even_two_mul _)
  · rintro ⟨hz,k,hk,he⟩
    exact ⟨hz,k,hk.trans h,he⟩

theorem usedCount_between {i j : ℕ} (h : i ≤ j) (none : ∀ k, i < k → k≤j → ¬ Even (b k)) :
    (seenEven j).card=(seenEven i).card := by
  have eq : (range (j+1)).filter (fun k => Even (b k)) = (range (i+1)).filter (fun k => Even (b k)) := by
    ext k
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨h',hk⟩
      refine ⟨?_,hk⟩
      by_contra! bad
      exact none k (by omega) (by omega) hk
    · rintro ⟨hk,he⟩
      exact ⟨by omega,he⟩
  simp only [seenEven,eq]

theorem usedCount_succ (i : ℕ) : (seenEven (i+1)).card ≤ (seenEven i).card+1 := by
  rw [seenEven_card,seenEven_card,sum_range_succ]
  unfold evenBit
  split <;> omega

theorem actual_least_half {i : ℕ} (h : Hyp) (hs : IsSquare (b i)) :
    ∃ z, b (i+1)=2*z ∧ IsLeast {x | 0 < x ∧ x ∉ usedAt i ∧ x.Coprime (b i).divisors.card} z := by
  have he := (h.1 i hs).two_dvd
  obtain ⟨z,hz⟩ := he
  refine ⟨z,hz,?_,?_⟩
  · have hpos := s_pos (i+1)
    change 0 < b (i+1) at hpos
    refine ⟨by omega,?_,?_⟩
    · rintro ⟨_,k,hk,hk'⟩
      have heq : k=i+1 := s_inj (hk'.trans hz.symm)
      omega
    · have hc := successor_coprime i
      rw [hz,Nat.coprime_mul_iff_left] at hc
      exact hc.2
  · intro x hx
    obtain ⟨hx,hm,hc⟩ := hx
    have htwo := Nat.prime_two.coprime_iff_not_dvd.mpr (odd_count_of_square (s_pos i).ne' hs)
    have free : 2*x ∉ terms i := by
      rintro hh
      exact hm ⟨hx,mem_terms.mp hh⟩
    have hle := s_le (m:=2*x) (by positivity) free (Nat.coprime_mul_iff_left.mpr ⟨htwo,hc⟩)
    change b (i+1) ≤ 2*x at hle
    omega

end
end A355

/- Real355 -/
namespace A355
open OMA.S_oeis_a355269

def Rep (u r : ℕ) (U : Set ℕ) : Prop :=
  Odd u ∧ 0 < r ∧ ∃ i, b i=r^2 ∧ idx (u^2) ≤ i ∧ i < idx ((u+2)^2) ∧ usedAt i=U

theorem initial_rep (cov : covers) (so : separated) : Rep 1 1 ∅ := by
  have e : b 0=1^2 := rfl
  refine ⟨by decide,by decide,0,e,(idx_of e).le,?_,usedAt_zero⟩
  have hh := idx_step so cov (u:=1) (by decide) (by decide)
  rwa [idx_of e] at hh

theorem half_value {i r z : ℕ} {U : Set ℕ} (h : Hyp) (hi : b i=r^2) (hu : usedAt i=U)
    (hmin : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z) :
    b (i+1)=2*z := by
  obtain ⟨w,hw,hm⟩ := actual_least_half h (i:=i) ⟨r,hi.trans (pow_two _)⟩
  rw [hi,hu] at hm
  exact hw.trans (congrArg (2*·) (hm.unique hmin))

theorem advance_rep {u r u' r' z : ℕ} {U U' : Set ℕ}
    (cov : covers) (so : separated) (h : Hyp) (re : Rep u r U)
    (limit : u' ≤ 1255515)
    (least : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z)
    (used : U'=insert z U)
    (o : u' = if (2*z).sqrt*(2*z).sqrt=2*z then u else u+2)
    (rval : r' = if (2*z).sqrt*(2*z).sqrt=2*z then (2*z).sqrt else u+2) :
    Rep u' r' U' := by
  obtain ⟨odd,_,i,hi,hl,hr,hU⟩ := re
  have value := half_value h hi hU least
  have hused := usedAt_succ least.1.1 value
  rw [hU,←used] at hused
  have posz := least.1.1
  by_cases square : (2*z).sqrt*(2*z).sqrt=2*z
  · rw [if_pos square] at o rval
    subst u' r'
    have hpos : 0 < (2*z).sqrt := Nat.sqrt_pos.mpr (by omega)
    refine ⟨odd,hpos,i+1,?_,by omega,?_,hused⟩
    · rw [value,pow_two,square]
    · by_contra! bad
      have eq : i+1=idx ((u+2)^2) := by omega
      have hnext : b (i+1)=(u+2)^2 := eq ▸ at_idx cov (by positivity)
      have hodd := (odd.add_even (by decide : Even (2:ℕ))).pow (n:=2)
      have heven : Even (b (i+1)) := value ▸ even_two_mul _
      rw [hnext] at heven
      exact (Nat.not_even_iff_odd.mpr hodd) heven
  · rw [if_neg square] at o rval
    subst u' r'
    have he : Even (b (i+1)) := value ▸ even_two_mul _
    have ns : ¬ IsSquare (b (i+1)) := fun sq => square (by simpa [value] using square_root _ sq)
    obtain ⟨hj,none⟩ := after_nonsquare so cov odd limit hl hr he ns
    have hodd := odd.add_even (by decide : Even (2:ℕ))
    let j := idx ((u+2)^2)
    refine ⟨hodd,by omega,j,at_idx cov (by positivity),le_rfl,idx_step so cov hodd limit,?_⟩
    exact (usedAt_between hj.le none).trans hused

theorem terminal_impossible {U : Set ℕ} {i r z : ℕ} (h : Hyp) (hi : b i=r^2)
    (hu : usedAt i=U) (here : Even r)
    (least : IsLeast {w : ℕ | 0 < w ∧ w ∉ U ∧ w.Coprime (r^2).divisors.card} z)
    (newSquare : IsSquare (2*z)) : False := by
  have val := half_value h hi hu least
  have hbad := h.2 i ⟨r,hi.trans (pow_two _)⟩ (val ▸ newSquare)
  apply hbad
  have h1 : Even (b i) := by
    rw [hi,pow_two]
    exact here.mul_right _
  have h2 : Even (b (i+1)) := val ▸ even_two_mul _
  exact iff_of_true h1 h2

end A355

/- LowOrderCoreShort -/
namespace A355

theorem prefix_square_order {T : ℕ} {f : ℕ → ℕ} (inj : Function.Injective f)
    (ok : ℕ → Bool) (accept : ∀ x : ℕ, Odd x → ok (x^2) = true)
    (cert : ((List.range (T+1)).map f).filter ok = (List.range 33).map (fun j => (2*j+1)^2))
    {r v i j : ℕ} (hr : Odd r) (hv : Odd v) (hrb : r ≤ 65) (hlt : r < v)
    (hi : f i=r^2) (hj : f j=v^2) : i < j := by
  have inside : r^2 ∈ (List.range 33).map (fun j => (2*j+1)^2) := by
    obtain ⟨k,hk⟩ := hr
    exact List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),by rw [hk]⟩
  rw [←cert] at inside
  obtain ⟨k,hk,hval⟩ := List.mem_map.mp (List.mem_filter.mp inside).1
  have hki := inj (hval.trans hi.symm)
  have hiT := List.mem_range.mp hk
  have inc : (((List.range (T+1)).map f).filter ok).Pairwise (· < ·) := by
    rw [cert,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} hab => Nat.pow_lt_pow_left (by omega : 2*a+1<2*b+1) (by decide))
  have hp := List.pairwise_map.mp (List.pairwise_filter.mp inc)
  have hpow : r^2 < v^2 := Nat.pow_lt_pow_left hlt (by decide)
  by_contra! hrev
  rcases Nat.lt_or_eq_of_le hrev with hji | hji
  · have lt' := List.pairwise_iff_getElem.mp hp j i (by simp;omega) (by simp;omega) hji
    simp only [List.getElem_range] at lt'
    rw [hi,hj] at lt'
    exact (not_lt_of_ge hpow.le) (lt' (accept _ hv) (accept _ hr))
  · subst j
    omega

end A355

/- OrdCore -/
namespace A355Ord
open A355269

abbrev Band := Nat × Nat

structure Snap where
  last : Nat
  ev : Band
  od : Band
  count : Nat
  deriving DecidableEq

def band (s : Snap) (p : Nat) : Band := if p=0 then s.ev else s.od

def low (d y p : Nat) (b : Band) : Bool :=
  (p == 0 && d%2 == 0) || (List.range ((y+1-p)/2-b.1)).all fun i =>
    b.2.testBit i || Nat.gcd (2*(b.1+i)+p) d != 1

def oddSq (y : Nat) : Bool :=
  y % 2 == 1 && Nat.sqrt y * Nat.sqrt y == y

def update (s : Snap) (y : Nat) : Snap :=
  let b := band s (y%2)
  let b' := insertFront b.1 b.2 (y/2)
  ⟨y,if y%2=0 then b' else s.ev,if y%2=0 then s.od else b',
    if oddSq y then s.count+1 else s.count⟩

def validate (s : Snap) (y : Nat) : Bool :=
  let d := factorWeight 1 24 s.last 1
  let b := band s (y%2)
  s.last > 0 && s.last ≤ 1255520 && d != 0 && y > 0 && b.1 ≤ y/2 &&
    !(b.2.testBit (y/2-b.1)) && Nat.gcd y d == 1 &&
    low d y 0 s.ev && low d y 1 s.od &&
    (y%2 == 0 || y < 253^2) &&
    (!oddSq y || y == (2*s.count+1)^2)

def decode (s : Snap) (c : Nat) : Nat :=
  let p := c%2
  2*((band s p).1+c/2)+p

def replay : Nat → Nat → Snap → Option Snap
  | 0,_,s => some s
  | k+1,z,s =>
    let y := decode s (z%512)
    if validate s y then replay k (z/512) (update s y) else none

end A355Ord

/- OrdSound -/
namespace A355Ord
open A355269

def marked (s : Snap) (x : Nat) : Prop :=
  usedPosition (band s (x%2)).1 (band s (x%2)).2 (x/2)

theorem oddSq_spec (y : Nat) : oddSq y = true ↔ Odd y ∧ IsSquare y := by
  simp only [oddSq,Bool.and_eq_true,beq_iff_eq]
  rw [← Nat.exists_mul_self]
  constructor
  · rintro ⟨hm,r,hr⟩
    exact ⟨Nat.odd_iff.mpr hm,r,hr.symm⟩
  · rintro ⟨ho,r,hr⟩
    exact ⟨Nat.odd_iff.mp ho,r,hr.symm⟩

theorem low_sound {d y p : Nat} {b : Band} (hp : p < 2) (hl : low d y p b = true)
    {j : Nat} (hjy : 2*j+p < y) (hc : Nat.Coprime (2*j+p) d) : usedPosition b.1 b.2 j := by
  by_cases below : j < b.1
  · exact Or.inl below
  apply Or.inr
  simp only [low,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hl
  rcases hl with ⟨rfl,hd⟩ | hl
  · have hd2 : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd
    have g : 2 ∣ Nat.gcd (2*j+0) d := Nat.dvd_gcd (by simp) hd2
    rw [hc.gcd_eq_one] at g
    omega
  · have hh := hl (j-b.1) (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne] at hh
    exact hh.resolve_right (by simp [show b.1+(j-b.1)=j by omega,hc.gcd_eq_one])

theorem put_sound (s : Snap) (y x : Nat) (hf : (band s (y%2)).1 ≤ y/2) :
    marked (update s y) x ↔ marked s x ∨ x=y := by
  by_cases hx : x%2=0 <;> by_cases hy : y%2=0
  · have hz : s.ev.1 ≤ y/2 := by simpa [band,hy] using hf
    simp only [marked,band,update,hx,hy,↓reduceIte,insertFront_spec _ _ _ _ hz]
    exact or_congr_right (by omega)
  · have hne : x≠y := by omega
    simp [marked,band,update,hx,hy,hne]
  · have hne : x≠y := by omega
    simp [marked,band,update,hx,hy,hne]
  · have hz : s.od.1 ≤ y/2 := by simpa [band,hy] using hf
    simp only [marked,band,update,hx,hy,↓reduceIte,insertFront_spec _ _ _ _ hz]
    exact or_congr_right (by omega)

structure Valid (s : Snap) (y : Nat) : Prop where
  hpos : 0 < s.last
  bound : s.last≤1255520
  nz : factorWeight 1 24 s.last 1 ≠ 0
  ypos : 0 < y
  front : (band s (y%2)).1≤y/2
  fresh : ¬marked s y
  coprime : Nat.Coprime y (factorWeight 1 24 s.last 1)
  least_occupied : ∀ x < y, Nat.Coprime x (factorWeight 1 24 s.last 1) → marked s x
  odd_bound : ¬Even y → y <253^2
  order : oddSq y = true → y=(2*s.count+1)^2

theorem valid_of_validate (s : Snap) (y : Nat) (h : validate s y = true) : Valid s y := by
  simp only [validate,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,Bool.not_eq_true',and_assoc] at h
  obtain ⟨hp,hb,hn,hy,hf,hfr,hg,he,ho,hyb,hs⟩ := h
  refine ⟨hp,hb,hn,hy,hf,?_,hg,?_,?_,?_⟩
  · rintro (hsmall|hbit)
    · omega
    · simp [hfr] at hbit
  · intro x hx hc
    have repr : 2*(x/2)+x%2 = x := by omega
    have hh : low (factorWeight 1 24 s.last 1) y (x%2) (band s (x%2)) = true := by
      by_cases h0 : x%2=0
      · simpa only [h0,band,↓reduceIte] using he
      · have h1 : x%2=1 := by omega
        simpa only [h1,band,Nat.one_ne_zero,↓reduceIte] using ho
    exact low_sound (j:=x/2) (Nat.mod_lt _ (by decide)) hh (by rwa [repr]) (by rwa [repr])
  · intro hno
    exact hyb.resolve_left (fun hz => hno (Nat.even_iff.mpr hz))
  · intro ht
    exact hs.resolve_left (by simp [ht])

end A355Ord

/- OrdCertShort -/
namespace A355Ord
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch0 : replay 256 0x80402010080c020100804020100804020100804020100804020e008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203050040201008040201008040201008040201008040601008040201008040201008040201008040201008200201008040201008040201008040201008040201008040201008040201008040201008040801008040201008040201008040201008040201008040201008040203008040602008040201008040201008040201008040201008040201008040203000100201008040201008040201008040201008040201008040001008040201008040201008040201008040208008040201008040201008040201020040201008040201008080001008040200 ⟨1,(1,0x0),(1,0x0),1⟩ = some ⟨487,(9,0xb6),(244,0x0),11⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch1 : replay 256 0x80402010080402010080402010080414010080402010080402010080402010080c0201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040208008040201008040201008040201008040201008040201008040201008040201008040201018040201008040201008040201008040201008040201008040201000040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201018000201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008042001008040201008040201008040201008040201008040201 ⟨487,(9,0xb6),(244,0x0),11⟩ = some ⟨989,(15,0x36),(495,0x0),16⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch2 : replay 256 0x80402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080406140080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010800402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008380201008040201018040201008040201008040203008040201008040201008040201008040201008040201008040201008040201008040201 ⟨989,(15,0x36),(495,0x0),16⟩ = some ⟨1495,(15,0x5b6),(748,0x0),19⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch3 : replay 256 0x80402010080402010080402010180402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010e0040201008040201008040201018040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008680201018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040201008040201008040203008580203008040201008040201008040201 ⟨1495,(15,0x5b6),(748,0x0),19⟩ = some ⟨2001,(15,0x6db6),(1001,0x0),22⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch4 : replay 256 0x804020100804020100804020100804020100804020100804020100804020100804020100804020100804060100804020100804020100804061a000040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040a030080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080044010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008044001018040201008040201008040201 ⟨2001,(15,0x6db6),(1001,0x0),22⟩ = some ⟨2503,(21,0x2db6),(1252,0x0),25⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch5 : replay 256 0x8040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008800201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008043801008040201008040201008040203008040201008040201008040201008040201008040201008040203008040201008040201008040201 ⟨2503,(21,0x2db6),(1252,0x0),25⟩ = some ⟨3011,(21,0x16db6),(1506,0x0),27⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch6 : replay 256 0x80402010080402010080402010080402010180402280280c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010180402010080402010080402010080402010080402010080c02010080402010080402010080402010080402260080402010080402010080402010080402010080406010080402010080402010080402010280c0205018040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040203110040201008040201 ⟨3011,(21,0x16db6),(1506,0x0),27⟩ = some ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch7 : replay 256 0x80402010080402010080402010080402010080402010080402010080402011700402010080402010080402010080402010080402010080406010080402010080402010080402010080402010080402010080402010080c02010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080402010080c02010080402010080406010080c0201008040201008040201008040201008b002010080402010080406010080402010080402010080402010080402010080402010080402010080402030080402010080402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201 ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ = some ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
private theorem ch8 : replay 100 0x80402010080402010080402010080402010080402010080402010080402010080c0201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040201008040601008040201008040201008040201008040201008040201008040201 ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ = some ⟨4225,(21,0xdb6db6),(2113,0x0),33⟩ := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 100000000 in
theorem prefix_certificate (P : Nat → Snap → Prop)
    (lift : ∀ i k z s s', P i s → replay k z s = some s' → P (i+k) s')
    (h0 : P 0 ⟨1,(1,0x0),(1,0x0),1⟩) : P 2148 ⟨4225,(21,0xdb6db6),(2113,0x0),33⟩ := by
  have h1 : P 256 ⟨487,(9,0xb6),(244,0x0),11⟩ := lift 0 256 _ _ _ h0 ch0
  have h2 : P 512 ⟨989,(15,0x36),(495,0x0),16⟩ := lift 256 256 _ _ _ h1 ch1
  have h3 : P 768 ⟨1495,(15,0x5b6),(748,0x0),19⟩ := lift 512 256 _ _ _ h2 ch2
  have h4 : P 1024 ⟨2001,(15,0x6db6),(1001,0x0),22⟩ := lift 768 256 _ _ _ h3 ch3
  have h5 : P 1280 ⟨2503,(21,0x2db6),(1252,0x0),25⟩ := lift 1024 256 _ _ _ h4 ch4
  have h6 : P 1536 ⟨3011,(21,0x16db6),(1506,0x0),27⟩ := lift 1280 256 _ _ _ h5 ch5
  have h7 : P 1792 ⟨3517,(21,0x1b6db6),(1759,0x0),30⟩ := lift 1536 256 _ _ _ h6 ch6
  have h8 : P 2048 ⟨4025,(21,0xdb6db6),(2013,0x0),32⟩ := lift 1792 256 _ _ _ h7 ch7
  have h9 : P 2148 ⟨4225,(21,0xdb6db6),(2113,0x0),33⟩ := lift 2048 100 _ _ _ h8 ch8
  exact h9
end A355Ord

/- OrdBridgeCoreShort -/
namespace A355Ord
open OMA.S_oeis_a355269 A355Ord A355269
noncomputable section

private abbrev b (i : Nat) := a (i+1)

def OrdinaryCountCorrect : Prop := ∀ n, 0 < n → n≤1255520 → factorWeight 1 24 n 1 ≠ 0 → factorWeight 1 24 n 1 = n.divisors.card

private def LowPrefix (i : ℕ) (s : Snap) : Prop :=
  b i = s.last ∧ (∀ x, marked s x ↔ x=0 ∨ x ∈ terms i) ∧
    (((List.range (i+1)).map b).filter oddSq = (List.range s.count).map (fun j => (2*j+1)^2)) ∧
    (∀ j ≤ i, ¬Even (b j) → b j < 253^2)

private theorem low_init : LowPrefix 0 ⟨1,(1,0),(1,0),1⟩ := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x
    change usedPosition (if x%2=0 then (1,0) else (1,0)).1 (if x%2=0 then (1,0) else (1,0)).2 (x/2) ↔ _
    simp [usedPosition,terms]
    omega
  · rfl
  · rintro j h hn
    have hj : j=0 := by omega
    subst j
    decide

private theorem low_step (countCorrect : OrdinaryCountCorrect) (i : ℕ) (s : Snap) (y : ℕ) (hh : LowPrefix i s) (ok : validate s y = true) :
    LowPrefix (i+1) (update s y) := by
  obtain ⟨hlast,hocc,hsort,hb⟩ := hh
  have h := valid_of_validate s y ok
  have hcount : factorWeight 1 24 s.last 1 = (b i).divisors.card := by
    rw [hlast]; exact countCorrect s.last h.hpos h.bound h.nz
  have hu : y ∉ terms i := fun hy => h.fresh ((hocc y).mpr (Or.inr hy))
  have cop : Nat.Coprime y (b i).divisors.card := hcount ▸ h.coprime
  have hmem : y ∈ {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card} := ⟨h.ypos,hu,cop⟩
  have eq : b (i+1) = y := by
    change sInf {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card} = y
    refine le_antisymm (Nat.sInf_le hmem) ?_
    let x := sInf {x : ℕ | 0 < x ∧ x ∉ terms i ∧ Nat.Coprime x ((terms i).headD 0).divisors.card}
    change y ≤ x
    by_contra! hlt
    obtain ⟨hx,hfree,hcop⟩ := Nat.sInf_mem ⟨y,hmem⟩
    have hm := h.least_occupied x hlt (by rw [hcount]; exact hcop)
    rcases (hocc x).mp hm with hz|hu
    · change 0 < x at hx
      omega
    · exact hfree hu
  refine ⟨eq,?_,?_,?_⟩
  · intro x
    rw [put_sound s y x h.front,hocc]
    change _ ↔ x = 0 ∨ x ∈ b (i+1) :: terms i
    simp only [List.mem_cons,eq]
    tauto
  · rw [List.range_succ,List.map_append,List.filter_append,hsort]
    simp only [List.map_cons,List.map_nil,eq]
    change _ ++ [y].filter oddSq = (List.range (if oddSq y then s.count+1 else s.count)).map _
    by_cases hy : oddSq y=true
    · rw [if_pos hy,List.range_succ,List.map_append]
      simp only [List.filter,hy,List.map_cons,List.map_nil]
      rw [h.order hy]
    · simp [hy]
  · intro j hj hn
    rcases Nat.le_succ_iff.mp hj with hj|rfl
    · exact hb _ hj hn
    · rw [eq] at hn ⊢
      exact h.odd_bound hn

private theorem low_lift (countCorrect : OrdinaryCountCorrect) (i k z : ℕ) (s u : Snap) (h : LowPrefix i s) (hr : replay k z s = some u) :
    LowPrefix (i+k) u := by
  induction k generalizing i z s with
  | zero => simpa [replay] using (show LowPrefix i u from (Option.some.inj hr) ▸ h)
  | succ k ih =>
    simp only [replay] at hr
    split at hr
    next hh =>
      have hn := low_step countCorrect i s _ h hh
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ _ _ hn hr
    next => contradiction

theorem low_squares_of_count (countCorrect : OrdinaryCountCorrect) : ∃ T, b T = 65^2 ∧
    ((List.range (T+1)).map b).filter oddSq = (List.range 33).map (fun j => (2*j+1)^2) ∧
    ∀ i ≤ T, ¬Even (b i) → b i < 253^2 := by
  obtain ⟨h,_,hf,hb⟩ := prefix_certificate LowPrefix (low_lift countCorrect) low_init
  exact ⟨2148,h,hf,hb⟩

end
end A355Ord

/- OrdBridgeShort -/
namespace A355
open A355Ord A355269

theorem low_squares : ∃ T, b T = 65^2 ∧
    ((List.range (T+1)).map b).filter oddSq = (List.range 33).map (fun j => (2*j+1)^2) ∧
    ∀ i ≤ T, ¬Even (b i) → b i < 253^2 := by
  apply low_squares_of_count
  intro n hp hb hn
  simpa using factorWeight_sound 1 24 n 1 hp hb hn

end A355

/- LowOrderShort -/
namespace A355

theorem small_separated {s u i j : ℕ} (hs : Odd s) (hu : Odd u) (hsmall : s≤65) (hlt : s < u)
    (hi : b i=s^2) (hj : b j=u^2) : i < j := by
  obtain ⟨T,_,hcert,_⟩ := low_squares
  apply prefix_square_order s_inj A355Ord.oddSq _ hcert hs hu hsmall hlt hi hj
  intro x hx
  exact (A355Ord.oddSq_spec _).mpr ⟨hx.pow,⟨x,pow_two _⟩⟩

end A355

/- SupportDefs -/
namespace A355269
def supportCount : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, j, g, rest, value =>
    if g=1 then value*(if rest=1 then 1 else 3) else
    let h := Nat.gcd rest g
    supportCount fuel (j+1) h (rest/h) (if h=g then value else value*(2*j+1))

def supportOfSquare (u : Nat) : Nat :=
  let g := Nat.gcd u 0x5c035b3fc6484c4f357a1cf84703ef9169ce647b4ee420b944f2f66ce6b250bb6bdf3a4d7a1ab4a17ae219013624e712fdd9050029f1e58698fce973462ca2f3e406aa7a7398dd88c463a07d35685ab659372298d523b99e857066cbed71d438ba36f7bbe9464613d14f7db2de42abb99c77587477d8f52ec150674ff5056ad8c6cff4a9eaf77e04c8ba1442c5910eab136b8aeba185c51f5bb7705daee5db223583675ea2378740c2daa1750c2ff1f601d610f3e302e254fb240453523e32ab11a29eeb6
  supportCount 24 1 g (u/g) 1

end A355269

/- SupportLayer -/
namespace A355269

def layer (q j g n : Nat) : Prop :=
  (∃ p, p.Prime ∧ p ∣ g ∧ q ∣ 2*(j+n.factorization p)+1) ∨
  (q=3 ∧ ∃ p, p.Prime ∧ p ∣ n ∧ ¬p ∣ g)

private theorem layer_rec (q j g n : Nat) (sg : Squarefree g) (npos : 0 < n) :
    let h := Nat.gcd n g
    layer q j g n ↔
      (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h) := by
  let h := Nat.gcd n g
  have hg : h ∣ g := Nat.gcd_dvd_right .. 
  have hn : h ∣ n := Nat.gcd_dvd_left ..
  have sh : Squarefree h := sg.squarefree_of_dvd hg
  have quot : n/h ≠ 0 := (Nat.div_pos (Nat.le_of_dvd npos hn) (Nat.pos_of_ne_zero sh.ne_zero)).ne'
  have mulid : n/h*h=n := Nat.div_mul_cancel hn
  have recurring (p : Nat) (pp : p.Prime) (ph : p∣h) :
      n.factorization p = (n/h).factorization p+1 := by
    have he := congrArg (fun k : Nat => k.factorization p) mulid
    simpa [Nat.factorization_mul quot sh.ne_zero,Nat.factorization_eq_one_of_squarefree sh pp ph] using he.symm
  have missing : (h ≠ g) ↔ ∃ p, p.Prime ∧ p ∣ g ∧ ¬p ∣ h := by
    change (¬h=g) ↔ _
    rw [Nat.Squarefree.ext_iff sh sg]
    constructor
    · intro no
      by_contra! hno
      apply no
      exact fun p pp => ⟨fun ph => ph.trans hg, hno p pp⟩
    · rintro ⟨p,pp,pg,notH⟩ eq
      exact notH ((eq p pp).mpr pg)
  have extra (p : Nat) (pp : p.Prime) :
      (p ∣ n ∧ ¬p ∣ g) ↔ (p ∣ n/h ∧ ¬p ∣ h) := by
    constructor
    · rintro ⟨pd,ng⟩
      have nh : ¬p∣h := fun ph => ng (ph.trans hg)
      rw [← mulid,pp.dvd_mul] at pd
      exact ⟨pd.resolve_right nh,nh⟩
    · rintro ⟨pn,nh⟩
      have pd : p ∣ n := by rw [←mulid]; exact pn.trans (dvd_mul_right ..)
      exact ⟨pd,fun pg => nh (Nat.dvd_gcd pd pg)⟩
  change layer q j g n ↔ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h)
  constructor
  · rintro (⟨p,pp,pg,qd⟩ | ⟨rfl,p,pp,pn,ng⟩)
    · by_cases ph : p∣h
      · exact Or.inr (Or.inl ⟨p,pp,ph,by simpa [recurring p pp ph,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using qd⟩)
      · have pno : ¬p∣n := fun x => ph (Nat.dvd_gcd x pg)
        exact Or.inl ⟨missing.mpr ⟨p,pp,pg,ph⟩,by simpa [Nat.factorization_eq_zero_of_not_dvd pno] using qd⟩
    · exact Or.inr (Or.inr ⟨rfl,p,pp,(extra p pp).mp ⟨pn,ng⟩⟩)
  · rintro (⟨neq,dv⟩ | ⟨p,pp,ph,qd⟩ | ⟨rfl,p,pp,pt,nh⟩)
    · obtain ⟨p,pp,pg,ph⟩ := missing.mp neq
      have pno : ¬p∣n := fun x => ph (Nat.dvd_gcd x pg)
      exact Or.inl ⟨p,pp,pg,by simpa [Nat.factorization_eq_zero_of_not_dvd pno] using dv⟩
    · exact Or.inl ⟨p,pp,ph.trans hg,by simpa [recurring p pp ph,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using qd⟩
    · exact Or.inr ⟨rfl,p,pp,(extra p pp).mpr ⟨pt,nh⟩⟩

theorem supportCount_spec (fuel q j g n val : Nat) (qp : q.Prime) (sg : Squarefree g)
    (npos : 0 < n) (ok : supportCount fuel j g n val ≠ 0) :
    q ∣ supportCount fuel j g n val ↔ q ∣ val ∨ layer q j g n := by
  induction fuel generalizing j g n val with
  | zero => exact False.elim (ok rfl)
  | succ fuel ih =>
    by_cases g1 : g=1
    · subst g
      by_cases n1 : n=1
      · subst n; simp [supportCount,layer,Nat.not_prime_one]
      · have np := Nat.minFac_prime n1
        have ex : ∃ p, p.Prime ∧ p ∣ n ∧ p ≠ 1 :=
          ⟨n.minFac,np,Nat.minFac_dvd _,np.ne_one⟩
        simp [supportCount,layer,n1,ex,qp.dvd_mul,Nat.dvd_prime Nat.prime_three,qp.ne_one,Nat.not_prime_one]
    · let h := Nat.gcd n g
      let val' := if h=g then val else val*(2*j+1)
      have sh : Squarefree h := sg.squarefree_of_dvd (Nat.gcd_dvd_right ..)
      have hn : h ∣ n := Nat.gcd_dvd_left ..
      have qt : 0 < n/h := Nat.div_pos (Nat.le_of_dvd npos hn) (Nat.pos_of_ne_zero sh.ne_zero)
      have eq : supportCount (fuel+1) j g n val = supportCount fuel (j+1) h (n/h) val' := by
        simp [supportCount,g1,h,val']
      rw [eq] at ok ⊢
      have lr : layer q j g n ↔ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h) := layer_rec q j g n sg npos
      rw [ih (j+1) h (n/h) val' sh qt ok,lr]
      change (q ∣ val' ∨ layer q (j+1) h (n/h)) ↔ q ∣ val ∨ (h≠g ∧ q∣2*j+1) ∨ layer q (j+1) h (n/h)
      by_cases same : h=g <;> simp [val',same,qp.dvd_mul,or_assoc]

end A355269

/- BigSupport -/
namespace A355269

def bigProduct : Nat := 0x5c035b3fc6484c4f357a1cf84703ef9169ce647b4ee420b944f2f66ce6b250bb6bdf3a4d7a1ab4a17ae219013624e712fdd9050029f1e58698fce973462ca2f3e406aa7a7398dd88c463a07d35685ab659372298d523b99e857066cbed71d438ba36f7bbe9464613d14f7db2de42abb99c77587477d8f52ec150674ff5056ad8c6cff4a9eaf77e04c8ba1442c5910eab136b8aeba185c51f5bb7705daee5db223583675ea2378740c2daa1750c2ff1f601d610f3e302e254fb240453523e32ab11a29eeb6
private theorem split_prod : bigProduct = 30030*trialDen := rfl

def factorCoprime : FactorTree → Bool
  | .leaf _ => true
  | .pair _ l r => (Nat.gcd l.den r.den == 1) && factorCoprime l && factorCoprime r

private theorem squarefree_tr (t : FactorTree) (hv : t.valid=true) (hc : factorCoprime t=true) :
    Squarefree t.den := by
  induction t with
  | leaf p =>
    exact (of_decide_eq_true hv : Nat.Prime p).squarefree
  | pair v l r il ir =>
    simp only [FactorTree.valid,Bool.and_eq_true,beq_iff_eq] at hv
    simp only [factorCoprime,Bool.and_eq_true,beq_iff_eq] at hc
    change Squarefree v
    rw [hv.1.1,Nat.squarefree_mul_iff]
    exact ⟨hc.1.1,il hv.1.2 hc.1.2,ir hv.2 hc.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coprime_tr : factorCoprime trialTree=true := by decide +kernel

theorem big_sqfree : Squarefree bigProduct := by
  rw [split_prod,Nat.squarefree_mul_iff]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [←trialTree_den]
  exact squarefree_tr trialTree trialTree_valid coprime_tr

theorem prime_dvd_big {p : Nat} (hp : p.Prime) (hb : p≤1121) : p∣bigProduct := by
  rw [split_prod,hp.dvd_mul]
  by_cases h : p∣30030
  · exact Or.inl h
  · have neq {k : Nat} (v : k∣30030) : p≠k := fun e => h (e ▸ v)
    exact Or.inr (trial_covers p (Finset.mem_range.mpr (by omega)) hp
      (neq (by decide)) (neq (by decide)) (neq (by decide))
      (neq (by decide)) (neq (by decide)) (neq (by decide)))

end A355269

/- EffectiveCount -/
namespace A355269

private theorem divisors_square {q u : Nat} (qp : q.Prime) (up : 0 < u) :
    q ∣ (u^2).divisors.card ↔ ∃ p, p.Prime ∧ p∣u ∧ q∣2*u.factorization p+1 := by
  rw [Nat.card_divisors (pow_ne_zero _ up.ne'),qp.prime.dvd_finsetProd_iff]
  simp [Nat.primeFactors_pow,Nat.factorization_pow,Nat.mem_primeFactors_of_ne_zero up.ne',
    and_assoc]

private theorem initial_layer {q u : Nat} (qp : q.Prime) (up : 0 < u) (ub : u≤1255520) :
    let g := Nat.gcd u bigProduct
    layer q 1 g (u/g) ↔ ∃ p, p.Prime ∧ p∣u ∧ q∣2*u.factorization p+1 := by
  let g := Nat.gcd u bigProduct
  have gu : g∣u := Nat.gcd_dvd_left ..
  have gP : g∣bigProduct := Nat.gcd_dvd_right ..
  have sq := big_sqfree.squarefree_of_dvd gP
  have qv := Nat.div_pos (Nat.le_of_dvd up gu) (Nat.pos_of_ne_zero sq.ne_zero)
  have mulid : u/g*g=u := Nat.div_mul_cancel gu
  have recu (p : Nat) (pp : p.Prime) (pg : p∣g) :
      u.factorization p = (u/g).factorization p+1 := by
    have he := congrArg (fun k : Nat => k.factorization p) mulid
    simpa [Nat.factorization_mul qv.ne' sq.ne_zero,Nat.factorization_eq_one_of_squarefree sq pp pg] using he.symm
  have outside (p : Nat) (pp : p.Prime) (pu : p∣u) (pg : ¬p∣g) : u.factorization p=1 := by
    have large : 1122 ≤ p := by
      by_contra! sm
      exact pg (Nat.dvd_gcd pu (prime_dvd_big pp (by omega)))
    have low := (pp.dvd_iff_one_le_factorization up.ne').mp pu
    by_contra! hd
    have p2 := (pp.pow_dvd_iff_le_factorization up.ne').mpr (show 2≤u.factorization p by omega)
    have le := Nat.le_of_dvd up p2
    have lim := Nat.pow_le_pow_left large 2
    omega
  change layer q 1 g (u/g) ↔ _
  constructor
  · rintro (⟨p,pp,pg,pd⟩ | ⟨rfl,p,pp,pd,pg⟩)
    · exact ⟨p,pp,pg.trans gu,by simpa [recu p pp pg,Nat.add_comm] using pd⟩
    · have pu : p∣u := by rw [←mulid]; exact pd.trans (dvd_mul_right ..)
      exact ⟨p,pp,pu,by rw [outside p pp pu pg]⟩
  · rintro ⟨p,pp,pu,pd⟩
    by_cases pg : p∣g
    · exact Or.inl ⟨p,pp,pg,by simpa [recu p pp pg,Nat.add_comm] using pd⟩
    · rw [outside p pp pu pg] at pd
      have eq : q=3 := ((Nat.dvd_prime Nat.prime_three).mp pd).resolve_left qp.ne_one
      rw [←mulid,pp.dvd_mul] at pu
      exact Or.inr ⟨eq,p,pp,pu.resolve_right pg,pg⟩

theorem supportOfSquare_spec (u q : Nat) (qp : q.Prime) (up : 0 < u) (ub : u≤1255520)
    (ok : supportOfSquare u≠0) : q∣supportOfSquare u ↔ q∣(u^2).divisors.card := by
  let g := Nat.gcd u bigProduct
  change supportCount 24 1 g (u/g) 1≠0 at ok
  change q∣supportCount 24 1 g (u/g) 1 ↔ _
  have sg : Squarefree g := big_sqfree.squarefree_of_dvd (Nat.gcd_dvd_right ..)
  have ug := Nat.div_pos (Nat.le_of_dvd up (Nat.gcd_dvd_left ..)) (Nat.pos_of_ne_zero sg.ne_zero)
  rw [supportCount_spec _ _ _ _ _ _ qp sg ug ok,divisors_square qp up]
  have h : layer q 1 g (u/g) ↔ _ := initial_layer qp up ub
  simp only [Nat.dvd_one,qp.ne_one,false_or]
  exact h
theorem effective_coprime (u z : Nat) (up : 0 < u) (ub : u≤1255520) (ok : supportOfSquare u≠0) :
    (supportOfSquare u).Coprime z ↔ (u^2).divisors.card.Coprime z := by
  rw [←not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
  constructor <;> rintro ⟨p,pp,hq,hz⟩
  · exact ⟨p,pp,(supportOfSquare_spec u p pp up ub ok).mp hq,hz⟩
  · exact ⟨p,pp,(supportOfSquare_spec u p pp up ub ok).mpr hq,hz⟩
end A355269

/- TotalCount -/
namespace A355269

private theorem half_index {p n k : Nat} (pp : 2≤p) (nn : n < 2^(k+1)) :
    n/p < 2^k := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
  exact nn.trans_le (by rw [pow_succ]; exact Nat.mul_le_mul_left _ pp)

private theorem strip_pos (k n p v : Nat) (pp : 2≤p) (np : 0 < n) (cap : n<2^k) :
    0 < (strip k n p v).1 ∧ (strip k n p v).1 ≤ n := by
  induction k generalizing n v with
  | zero => simp at cap; omega
  | succ k ih =>
    simp only [strip]
    split
    next hd =>
      have dv := Nat.dvd_of_mod_eq_zero hd
      have low := Nat.div_pos (Nat.le_of_dvd np dv) (by omega : 0 < p)
      obtain ⟨pos,le⟩ := ih _ (v+1) low (half_index pp cap)
      exact ⟨pos,le.trans (Nat.div_le_self ..)⟩
    next => exact ⟨np,le_rfl⟩

private theorem count_pos (k n acc : Nat) (np : 0 < n) (ub : n≤1255520)
    (cap : n<2^k) (ap : 0 < acc) : 0 < factorGcd k n acc := by
  induction k generalizing n acc with
  | zero => simp at cap; omega
  | succ k ih =>
    by_cases n1 : n=1
    · simp [factorGcd,n1,ap]
    have ⟨pf,pd⟩ := smallFactor_spec n (by omega) ub
    let p := smallFactor n
    have pl : 2 ≤ p := pf.two_le
    by_cases hp : p=n
    · change smallFactor n=n at hp
      simp [factorGcd,n1,hp,ap]
    have dp := Nat.div_pos (Nat.le_of_dvd np pd) (by omega : 0 < p)
    let w := strip 24 (n/p) p 1
    have u24 : n/p<2^24 := (Nat.div_le_self ..).trans_lt (by omega)
    obtain ⟨wp,wl⟩ := strip_pos 24 (n/p) p 1 pl dp u24
    have wk : w.1<2^k := wl.trans_lt (half_index pl cap)
    have wa : 0 < acc*(2*w.2+1) := Nat.mul_pos ap (by omega)
    have uu : w.1≤1255520 := wl.trans ((Nat.div_le_self ..).trans ub)
    change smallFactor n≠n at hp
    simpa only [factorGcd,n1,hp,↓reduceIte] using ih w.1 (acc*(2*w.2+1)) wp uu wk wa

theorem exact_count_pos (n : Nat) (np : 0 < n) (ub : n≤1255520) : 0 < factorGcd 24 n 1 :=
  count_pos 24 n 1 np ub (by omega) (by decide)

end A355269

/- FastThird355 -/
namespace A355269

private theorem thirdCarry_bits (x i : Nat) (hi : i < Nat.log2 (x ^^^ (x+1))) :
    x.testBit i = true := by
  induction x using Nat.strong_induction_on generalizing i with
  | h x ih =>
    let q := x/2
    by_cases h : x%2=0
    · have h0 : x = Nat.bit false q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      rw [h1,h0,Nat.xor_bit,Nat.xor_self] at hi
      change i < 0 at hi
      omega
    · have h0 : x = Nat.bit true q := by simp [Nat.bit_val,q]; omega
      have h1 : x+1 = Nat.bit false (q+1) := by simp [Nat.bit_val,q]; omega
      have nn : q ^^^ (q+1) ≠ 0 := by
        intro hn
        have hw := congrArg (fun z : Nat => q ^^^ z) hn
        simp at hw
      have logstep : (Nat.bit true (q ^^^ (q+1))).log2 = (q ^^^ (q+1)).log2+1 := by
        rw [Nat.log2_def]
        simp only [Nat.bit_val,Bool.toNat_true]
        rw [if_pos (by omega), show (2*(q ^^^ (q+1))+1)/2 = (q ^^^ (q+1)) by omega]
      rw [h1,h0,Nat.xor_bit] at hi
      change i < (Nat.bit true (q ^^^ (q+1))).log2 at hi
      rw [logstep] at hi
      rw [h0]
      cases i with
      | zero => simp
      | succ i =>
        rw [Nat.testBit_bit_succ]
        exact ih q (by dsimp [q]; omega) i (by omega)

private def thirdFiveMask : Nat := 0x1084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421

private theorem thirdFiveMask_sound :
    ∀ j : Fin 605, thirdFiveMask.testBit j.val = true → j.val % 5 = 0 := by decide +kernel

private theorem third_skip (d r : Nat) {n f b : Nat} (hr : r ≤ n)
    (bad : ∀ i < r, b.testBit i = true ∨ Nat.gcd d (3*(f+i)) ≠ 1) :
    firstAvailable false d n f b = firstAvailable false d (n-r) (f+r) (b >>> r) := by
  induction r generalizing n f b with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h0 := bad 0 (by omega)
      have hno : ¬(b % 2 = 0 ∧ d.gcd (3*f) = 1) := by
        simp only [Nat.add_zero, ← Nat.mod_two_eq_one_iff_testBit_zero] at h0
        omega
      have one : firstAvailable false d (n+1) f b = firstAvailable false d n (f+1) (b/2) := by
        simp [firstAvailable, hno]
      have rest : ∀ i < r, (b/2).testBit i = true ∨ d.gcd (3*(f+1+i)) ≠ 1 := by
        intro i hi
        simpa only [Nat.testBit_add_one, show f+(i+1)=f+1+i by omega] using bad (i+1) (by omega)
      rw [one, ih (by omega : r ≤ n) rest]
      rw [show f+1+r=f+(r+1) by omega]
      simp only [Nat.succ_sub_succ_eq_sub]
      rw [← Nat.shiftRight_one b, ← Nat.shiftRight_add, Nat.add_comm 1 r]

def fastThird (d f b : Nat) : Nat :=
  if d % 5 = 0 then
    let masked := b ||| (thirdFiveMask >>> (f%5))
    let r := min 600 (masked ^^^ (masked+1)).log2
    firstAvailable false d (600-r) (f+r) (b >>> r)
  else firstAvailable false d 600 f b

theorem fastThird_eq (d f b : Nat) : fastThird d f b = firstAvailable false d 600 f b := by
  by_cases hd : d % 5 = 0
  · simp only [fastThird,if_pos hd]
    let masked := b ||| (thirdFiveMask >>> (f%5))
    let r := min 600 (masked ^^^ (masked+1)).log2
    change firstAvailable false d (600-r) (f+r) (b >>> r) = _
    symm
    apply third_skip _ _ (min_le_left ..)
    intro i hi
    have hc := thirdCarry_bits masked i (hi.trans_le (min_le_right ..))
    simp only [masked,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at hc
    rcases hc with hb|hb
    · exact Or.inl hb
    · right
      have h605 : f%5+i < 605 := by have hr : r ≤ 600 := min_le_left ..; omega
      have he := thirdFiveMask_sound ⟨f%5+i,h605⟩ hb
      change (f%5+i)%5=0 at he
      have h5 : 5 ∣ (3*(f+i)) := dvd_mul_of_dvd_right
        (Nat.dvd_of_mod_eq_zero (by simpa only [Nat.mod_add_mod] using he)) _
      have hh := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hd) h5
      intro heq
      rw [heq] at hh
      omega
  · simp [fastThird,hd]

end A355269

/- QuickThird -/
namespace A355269

private theorem find_congr {d e : Nat} (hc : ∀ z, d.Coprime z ↔ e.Coprime z)
    (b : Bool) (fuel front bits : Nat) : firstAvailable b d fuel front bits =
      firstAvailable b e fuel front bits := by
  have gb (z : Nat) : (Nat.gcd d z == 1) = (Nat.gcd e z == 1) := by
    apply Bool.eq_iff_iff.mpr
    simpa [Nat.coprime_iff_gcd_eq_one] using hc z
  induction fuel generalizing front bits with
  | zero => rfl
  | succ k ih =>
    simp only [firstAvailable,gb,ih]

theorem candidate_congr (s : State) {d e : Nat} (hd : d ≠ 0) (he : e ≠ 0)
    (hc : ∀z, d.Coprime z ↔ e.Coprime z) : candidate s d = candidate s e := by
  have cc := hc 3
  have flip (x : Nat) : x.Coprime 3 ↔ ¬3∣x := Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd
  rw [flip d,flip e] at cc
  have ad : d%3=0 ↔ e%3=0 := by
    constructor
    · intro h
      by_contra hn
      have no : ¬3∣e := fun z => hn (Nat.mod_eq_zero_of_dvd z)
      exact cc.mpr no (Nat.dvd_of_mod_eq_zero h)
    · intro h
      by_contra hn
      have no : ¬3∣d := fun z => hn (Nat.mod_eq_zero_of_dvd z)
      exact cc.mp no (Nat.dvd_of_mod_eq_zero h)
  simp only [candidate,hd,he,decide_false,Bool.false_or,find_congr hc,ad]

def fastCandidate (s : State) (d : Nat) : Option Nat :=
  let normal := firstAvailable true d 600 s.normalFront s.normalBits
  if d=0 || normal=0 then none else
    if d%3=0 then some normal else
      let third := fastThird d s.thirdFront s.thirdBits
      if third=0 then none else some (min normal third)

theorem fastCandidate_eq (s : State) (d : Nat) : fastCandidate s d = candidate s d := by
  simp only [fastCandidate,candidate,fastThird_eq]

def stepQuick (s : State) : Option State :=
  if 0 < s.root && s.root ≤ 1255520 then (fastCandidate s (supportOfSquare s.root)).map (advance s) else none

def runQuick : Nat → State → Option State
  | 0, s => some s
  | k+1, s => match stepQuick s with
    | none => none
    | some t => runQuick k t

private theorem stepQuick_sound {s t : State} (h : stepQuick s = some t) : step s = some t := by
  unfold stepQuick at h
  split at h
  next hb =>
    rw [fastCandidate_eq] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    obtain ⟨hp,hl⟩ := hb
    have ok : supportOfSquare s.root ≠ 0 := by
      intro he
      simp [candidate,he] at h
    have old := (exact_count_pos s.root hp hl).ne'
    have d : factorGcd 24 s.root 1 = (s.root^2).divisors.card := by
      rw [factorGcd_eq] at old ⊢
      simpa using factorWeight_sound 2 24 s.root 1 hp hl old
    have eq := candidate_congr s ok old (fun z => d ▸ effective_coprime s.root z hp hl ok)
    rw [step_eq_map,←eq]
    exact h
  next => contradiction

theorem runQuick_sound {k : Nat} {s t : State} (h : runQuick k s = some t) :
    run k s = some t := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    cases he : stepQuick s with
    | none => simp [runQuick,he] at h
    | some v =>
      have old := stepQuick_sound he
      simpa only [run,old] using ih (s:=v) (by simpa only [runQuick,he] using h)

end A355269

/- FastMasksNext355 -/
namespace A355269.FastSquare
def stripes (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => let v := stripes s n; v ||| (v <<< (s*2^n))

private theorem stripes_bits {s : ℕ} (_hs : 0 < s) (n i : ℕ) :
    (stripes s n).testBit i=true ↔ ∃ j < 2^n, i=s*j := by
  induction n generalizing i with
  | zero =>
    simp [stripes,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ n ih =>
    simp only [stripes,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,pow_succ]
    constructor
    · rintro (⟨j,hj,h⟩|⟨hle,j,hj,h⟩)
      · exact ⟨j,by omega,h⟩
      · refine ⟨2^n+j,by omega,?_⟩
        rw [Nat.mul_add];omega
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j<2^n
      · exact Or.inl ⟨j,h,rfl⟩
      · right
        exact ⟨Nat.mul_le_mul_left _ (by omega), j-2^n,by omega,(Nat.mul_sub ..).symm⟩

def fromIndex (lo s : ℕ) : ℕ :=
  let q := 2*((lo/s)/2)+1
  if s*q < lo then q+2 else q

def stride (lo len s : ℕ) : ℕ :=
  let a := (s*fromIndex lo s-lo)/2
  if a < len then
    let top := (len-1-a)/s
    (stripes s (if top=0 then 0 else Nat.log 2 top+1) <<< a) % 2^len
  else 0

private theorem stride_bits {lo len s i : ℕ} (hl : lo%2=1) (hso : s%2=1) (hi : i < len) :
    (stride lo len s).testBit i=true ↔ s ∣ lo+2*i := by
  let q := 2*((lo/s)/2)+1
  let u := fromIndex lo s
  let a := (s*u-lo)/2
  have hs : 0 < s := by omega
  have hql : q ≤ lo/s+1 := by dsimp only [q]; omega
  have hqh : lo/s < q+2 := by dsimp only [q]; omega
  have hqo : q%2=1 := by dsimp [q];omega
  have huo : u%2=1 := by dsimp [u,fromIndex];split <;> omega
  have hulo : lo ≤ s*u := by
    dsimp [u,fromIndex]
    split
    · have hq : lo/s < q+2 := by dsimp [q];omega
      exact (Nat.div_lt_iff_lt_mul hs).mp hq |>.le |>.trans_eq (Nat.mul_comm ..)
    · omega
  have hua : s*u=lo+2*a := by
    have he : (s*u)%2=1 := by rw [Nat.mul_mod,hso,huo]
    dsimp [a];omega
  have hprog : (∃ j, i=a+s*j) ↔ s ∣ lo+2*i := by
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨u+2*j,?_⟩
      rw [Nat.mul_add]
      nlinarith only [hua]
    · rintro ⟨k,hk⟩
      have hko : k%2=1 := by
        have he:=congrArg (·%2) hk
        rw [Nat.mul_mod s k 2,hso] at he
        omega
      have hkl : lo/s ≤ k := Nat.div_le_of_le_mul (by omega : lo ≤ s*k)
      have hu : u ≤ k := by
        change (if s*q < lo then q+2 else q) ≤ k
        split
        next hh =>
          have hneq : q ≠ k := fun e => by rw [e,←hk] at hh;omega
          omega
        next => omega
      refine ⟨(k-u)/2,?_⟩
      have hk2 : k=u+2*((k-u)/2) := by omega
      have hx := congrArg (s*·) hk2
      nlinarith only [hx,hk,hua]
  change ((if a < len then (stripes s (if (len-1-a)/s=0 then 0 else Nat.log 2 ((len-1-a)/s)+1) <<< a) % 2^len else 0).testBit i = true) ↔ _
  rw [←hprog]
  split
  next ha =>
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp only [hi,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,stripes_bits hs]
    constructor
    · rintro ⟨h,j,_,he⟩;exact ⟨j,by omega⟩
    · rintro ⟨j,h⟩
      have he : s*j ≤ len-1-a := by omega
      have hj := (Nat.le_div_iff_mul_le hs).mpr (by simpa only [Nat.mul_comm j s] using he : j*s ≤ len-1-a)
      refine ⟨by omega,j,?_,by omega⟩
      split
      next hc => simp;omega
      next => exact hj.trans_lt (Nat.lt_pow_succ_log_self (by decide) _)
  next ha =>
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
    rintro ⟨j,h⟩;omega

def stripeFor (lo len d : ℕ) : ℕ := stride lo len (d*d)

private theorem stripeFor_bits {lo len d i : ℕ} (hl : lo % 2 = 1) (hd : d % 2 = 1) (hi : i < len) :
    (stripeFor lo len d).testBit i = true ↔ d*d ∣ lo+2*i :=
  stride_bits hl (by rw [Nat.mul_mod,hd]) hi

def primes : List ℕ := ((List.range 560).map (fun j => 2*j+3)).filter
  (fun p => p.gcd 105 == 1 || 105 % p == 0)

private theorem list_covers (p : ℕ) (hbp : p ∈ Finset.range 1122)
    (hp : p.Prime) (hn : p ≠ 2) : p ∈ primes := by
  have hb := Finset.mem_range.mp hbp
  obtain ⟨k,he⟩ := hp.odd_of_ne_two hn
  have h2 := hp.two_le
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(p-3)/2,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  by_cases hd : p ∣ 105
  · simp [Nat.mod_eq_zero_of_dvd hd]
  · have hcop := hp.coprime_iff_not_dvd.mpr hd
    simp [show p.gcd 105 = 1 from hcop]

private theorem list_odd (p : ℕ) (h : p ∈ primes) : p % 2 = 1 ∧ 1 < p := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  change 2*j+3 = p at hj
  omega

private def combine (lo len : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: l => stripeFor lo len p ||| combine lo len l

private theorem combine_iff {lo len i : ℕ} (l : List ℕ) :
    (combine lo len l).testBit i = true ↔ ∃ p ∈ l, (stripeFor lo len p).testBit i = true := by
  induction l with
  | nil => simp [combine]
  | cons p l ih => simp [combine,Nat.testBit_or,ih]

def mask (lo len : ℕ) : ℕ := combine lo len primes

theorem mask_sound {lo len i : ℕ} (hodd : lo%2=1) (hi : i < len) (hp : 1 < lo+2*i)
    (hb : lo+2*i ≤ 1255520) (hm : (mask lo len).testBit i=false) : Squarefree (lo+2*i) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hprime hd
  have hs := Nat.le_of_dvd (by omega : 0 < lo+2*i) hd
  have hbound : p < 1122 := by nlinarith
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hd
    omega
  have hmem := list_covers p (Finset.mem_range.mpr hbound) hprime hp2
  have hh := (combine_iff primes).mpr ⟨p,hmem,(stripeFor_bits hodd (list_odd p hmem).1 hi).mpr hd⟩
  change (mask lo len).testBit i = true at hh
  simp_all

theorem mask_true {lo len i : ℕ} (hodd : lo%2=1) (hi : i < len)
    (hm : (mask lo len).testBit i=true) : ¬ Squarefree (lo+2*i) := by
  change (combine lo len primes).testBit i = true at hm
  obtain ⟨p,hp,hh⟩ := (combine_iff (lo:=lo) (len:=len) (i:=i) primes).mp hm
  have hd := (stripeFor_bits hodd (list_odd p hp).1 hi).mp hh
  intro sf
  have unit := Nat.isUnit_iff.mp (sf p hd)
  have := (list_odd p hp).2
  omega

private def unionMasks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => unionMasks f n ||| f n

private theorem unionMasks_contains {f : ℕ → ℕ} {i j n : ℕ} (hj : j < n)
    (h : (f j).testBit i = true) : (unionMasks f n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [unionMasks,Nat.testBit_or]
    by_cases he : j=n
    · subst j
      simp [h]
    · simp [ih (by omega)]

private def markMultiple (lo len v : ℕ) : ℕ :=
  if lo ≤ v ∧ v < lo+2*len ∧ (v-lo)%2=0 then 2^((v-lo)/2) else 0

private theorem markMultiple_self {lo len i : ℕ} (hi : i < len) :
    (markMultiple lo len (lo+2*i)).testBit i = true := by
  simp [markMultiple,show lo+2*i-lo=2*i by omega, show lo+2*i < lo+2*len by omega]

def cube (lo len : ℕ) : ℕ :=
  let first := lo.sqrt
  let last := (lo+2*len).sqrt
  unionMasks (fun j => markMultiple lo len ((first+j)*(first+j))) (last+1-first) |||
    unionMasks (fun j => stride lo len ((2*j+3)^3)) 54

theorem cube_sound {lo len i : ℕ} (hodd : lo % 2 = 1) (hi : i < len)
    (hp : 1 < lo+2*i) (hb : lo+2*i ≤ 1255520)
    (hmask : (cube lo len).testBit i = false) :
    (¬ IsSquare (lo+2*i)) ∧ ∀ p : ℕ, p.Prime → ¬ p^3 ∣ lo+2*i := by
  unfold cube at hmask
  rw [Nat.testBit_or,Bool.or_eq_false_iff] at hmask
  constructor
  · rintro ⟨k,hk⟩
    have hs : (lo+2*i).sqrt = k := by rw [hk, Nat.sqrt_eq]
    have hfirst : lo.sqrt ≤ k := by rw [←hs]; exact Nat.sqrt_le_sqrt (by omega)
    have hlast : k ≤ (lo+2*len).sqrt := by rw [←hs]; exact Nat.sqrt_le_sqrt (by omega)
    obtain ⟨hm,_⟩ := hmask
    suffices h : (unionMasks (fun j => markMultiple lo len ((lo.sqrt+j)*(lo.sqrt+j)))
        ((lo+2*len).sqrt+1-lo.sqrt)).testBit i = true by simp_all
    apply unionMasks_contains (j:=k-lo.sqrt) (by omega)
    rw [show lo.sqrt+(k-lo.sqrt)=k by omega,←hk]
    exact markMultiple_self hi
  · intro p hprime hd
    have hsq := Nat.le_of_dvd (by omega : 0 < lo+2*i) hd
    have hbound : p ≤ 109 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (by omega : 110 ≤ p) 3
      norm_num at hh
      omega
    have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := hd
      norm_num at hk
      omega
    obtain ⟨a,ha⟩ := hprime.odd_of_ne_two hp2
    let j := (p-3)/2
    have hjs : 2*j+3=p := by dsimp [j]; have := hprime.two_le; omega
    have hj : j<54 := by dsimp [j]; omega
    obtain ⟨_,hm⟩ := hmask
    have hpodd : p%2=1 := by omega
    have hcodd : (p^3)%2=1 := by rw [Nat.pow_mod,hpodd]
    have hit := (stride_bits (s:=p^3) hodd hcodd hi).mpr hd
    have hhit : (unionMasks (fun k => stride lo len ((2*k+3)^3)) 54).testBit i=true := by
      apply unionMasks_contains (j:=j) hj
      simpa only [hjs] using hit
    rw [hhit] at hm
    contradiction

end A355269.FastSquare

namespace A355269

def fastSquareMask (lo len : ℕ) : ℕ :=
  if lo % 2 = 1 then FastSquare.mask lo len % 2^len else 0

theorem fastSquareMask_sound {lo len i : ℕ} (hodd : lo % 2 = 1) (hi : i < len)
    (hp : 1 < lo+2*i) (hb : lo+2*i ≤ 1255520)
    (hmask : (fastSquareMask lo len).testBit i = false) : Squarefree (lo+2*i) := by
  apply FastSquare.mask_sound hodd hi hp hb
  simpa [fastSquareMask,hodd,Nat.testBit_mod_two_pow,hi] using hmask

theorem fastSquareMask_true {lo len i : ℕ}
    (hmask : (fastSquareMask lo len).testBit i = true) : ¬Squarefree (lo+2*i) := by
  by_cases ho : lo % 2 = 1
  · simp only [fastSquareMask, if_pos ho, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hmask
    exact FastSquare.mask_true ho hmask.1 hmask.2
  · simp [fastSquareMask,ho] at hmask

def fastCubeMask (lo len : ℕ) : ℕ := FastSquare.cube lo len

theorem fastCubeMask_sound {lo len i : ℕ} (hodd : lo % 2 = 1) (hi : i < len)
    (hp : 1 < lo+2*i) (hb : lo+2*i ≤ 1255520)
    (hmask : (fastCubeMask lo len).testBit i = false) :
    (¬IsSquare (lo+2*i)) ∧ ∀ p : ℕ, p.Prime → ¬p^3 ∣ lo+2*i :=
  FastSquare.cube_sound hodd hi hp hb hmask

end A355269

/- Jump355 -/
namespace A355269

def normZ (f : Nat) := (3*f-1)/2

private theorem normZ_spec {f : Nat} (hf : 0 < f) :
    0 < normZ f ∧ normZ f%3≠0 ∧ normZ f-normZ f/3=f := by
  dsimp [normZ]
  omega

def jump (s : State) (k : Nat) : State :=
  ⟨s.root+2*k,s.root+2*k,s.normalFront+k,0,s.thirdFront,s.thirdBits⟩

private theorem count_sound {r : Nat} (hp : 0 < r) (hb : r ≤ 1255520) :
    factorGcd 24 r 1 = (r^2).divisors.card := by
  have old := (exact_count_pos r hp hb).ne'
  rw [factorGcd_eq] at old ⊢
  simpa using factorWeight_sound 2 24 r 1 hp hb old

theorem regular_step {s : State} (hs : s.root=s.oddRoot) (hz : s.normalBits=0)
    (hf : 0 < s.normalFront) (hp : 0 < s.root) (hb : s.root ≤ 1255520)
    (h3 : 3 ∣ (s.root^2).divisors.card)
    (hc : (s.root^2).divisors.card.Coprime (normZ s.normalFront))
    (hn : (2*normZ s.normalFront).sqrt*(2*normZ s.normalFront).sqrt≠2*normZ s.normalFront) :
    step s=some (jump s 1) := by
  let d := factorGcd 24 s.root 1
  let z := normZ s.normalFront
  obtain ⟨zp,z3,zi⟩ := normZ_spec hf
  change 0 < z at zp
  change z%3≠0 at z3
  change z-z/3=s.normalFront at zi
  have de := count_sound hp hb
  have gd : Nat.gcd d z=1 := by rw [←de] at hc; exact hc
  have dz := Nat.mod_eq_zero_of_dvd h3
  rw [←de] at dz
  have dn := (exact_count_pos s.root hp hb).ne'
  have hfind : firstAvailable true d 600 s.normalFront s.normalBits = z := by
    change firstAvailable true d (599+1) _ _ = _
    rw [firstAvailable]
    change (if _ then _ else _) = _
    have g := gd
    change Nat.gcd d ((3*s.normalFront-1)/2)=1 at g
    simp [hz,g,z,normZ]
  rw [step_eq_map]
  change (candidate s d).map (advance s)=some (jump s 1)
  have cand : candidate s d=some z := by
    simp [candidate,hfind,dn,dz,zp.ne',d] at *
  rw [cand,Option.map_some]
  congr 1
  simp [advance,z3,hn,jump,zi,hz,insertFront,hs.symm,z] at *
  decide

def eligibleB (r f : Nat) : Prop :=
  3 ∣ (r^2).divisors.card ∧ (r^2).divisors.card.Coprime (normZ f)

theorem squarefree_good {r f : Nat} (hr : 1 < r) (sf : Squarefree r) (hf : 0 < f) :
    eligibleB r f := by
  have hp : r≠0 := by omega
  have cop (q : Nat) (hq : q.Prime) :
      q ∣ (r^2).divisors.card ↔ q=3 := by
    rw [Nat.card_divisors (pow_ne_zero _ hp),hq.prime.dvd_finsetProd_iff]
    simp only [Nat.primeFactors_pow _ (by decide : 2≠0),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
    constructor
    · rintro ⟨p,pp,qd⟩
      obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp pp
      rw [Nat.factorization_eq_one_of_squarefree sf prime dv] at qd
      exact ((Nat.dvd_prime Nat.prime_three).mp qd).resolve_left hq.ne_one
    · rintro rfl
      have pp := Nat.minFac_prime (by omega : r≠1)
      have pd := Nat.minFac_dvd r
      exact ⟨r.minFac,Nat.mem_primeFactors.mpr ⟨pp,pd,hp⟩,by
        rw [Nat.factorization_eq_one_of_squarefree sf pp pd] <;> decide⟩
  refine ⟨(cop _ Nat.prime_three).mpr rfl,?_⟩
  by_contra bad
  obtain ⟨q,hq,qd,qz⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have eq := (cop q hq).mp qd
  subst q
  exact (normZ_spec hf).2.1 (Nat.mod_eq_zero_of_dvd qz)
end A355269

/- BatchSound355 -/
namespace A355269
def scheduleLen : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,pack => max 1 (pack%256) + scheduleLen m (pack/256)


end A355269

/- CubeGood355 -/
namespace A355269
theorem cube_good {r f : ℕ} (rp : 1 < r) (fp : 0 < f)
    (sq : ¬IsSquare r) (cube : ∀p : ℕ, p.Prime → ¬p^3 ∣ r)
    (z5 : normZ f % 5 ≠ 0) : eligibleB r f := by
  have rn : r≠0 := by omega
  have count (q : ℕ) (hq : q.Prime) :
      q ∣ (r^2).divisors.card ↔ ∃ p ∈ r.primeFactors, q ∣ 2*r.factorization p+1 := by
    rw [Nat.card_divisors (pow_ne_zero _ rn),hq.prime.dvd_finsetProd_iff]
    simp only [Nat.primeFactors_pow _ (by decide : 2≠0),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
  have exp12 (p : ℕ) (hp : p∈r.primeFactors) : r.factorization p=1 ∨ r.factorization p=2 := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have low : 1 ≤ r.factorization p := (pp.pow_dvd_iff_le_factorization rn).mp (by simpa using pd : p^1 ∣ r)
    have top : ¬ 3 ≤ r.factorization p := fun h =>
      cube p pp ((Nat.Prime.pow_dvd_iff_le_factorization pp rn).mpr h)
    omega
  have one : ∃p∈r.primeFactors, r.factorization p=1 := by
    by_contra! no
    apply sq
    rw [←Nat.prod_factorization_pow_eq_self rn]
    apply Finset.isSquare_prod
    intro p pw
    have mem : p∈r.primeFactors := by simpa using pw
    have h := (exp12 p mem).resolve_left (no p mem)
    rw [h]; exact ⟨p,pow_two p⟩
  obtain ⟨p,pp,pe⟩ := one
  refine ⟨(count 3 Nat.prime_three).mpr ⟨p,pp,by rw [pe]⟩,?_⟩
  by_contra bad
  obtain ⟨q,hq,qd,qz⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨u,um,ud⟩ := (count q hq).mp qd
  rcases exp12 u um with h|h <;> rw [h] at ud
  · have eq := ((Nat.dvd_prime Nat.prime_three).mp ud).resolve_left hq.ne_one
    subst q
    have vz : normZ f % 3 ≠ 0 := by dsimp [normZ];omega
    exact vz (Nat.mod_eq_zero_of_dvd qz)
  · have eq := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp ud).resolve_left hq.ne_one
    exact z5 (Nat.mod_eq_zero_of_dvd (eq ▸ qz))
end A355269

/- BatchCube355 -/
namespace A355269

def checkSelected (r f cube : Nat) : Nat → Nat → Bool
  | 0, bits => bits==0
  | fuel+1, bits =>
    if bits=0 then true else
    let i := bits.log2
    let s := r+2*i
    let z := normZ (f+i)
    let d := supportOfSquare s
    ((!cube.testBit i && z%5 != 0) || (d != 0 && d%3==0 && Nat.gcd d z==1)) &&
      checkSelected r f cube fuel (bits ^^^ (2^i))

theorem selected_sound {r f c fuel bits i : Nat} (h : checkSelected r f c fuel bits=true)
    (bit : bits.testBit i=true) (hr : 1 < r+2*i) (hf : 0 < f+i) (hu : r+2*i ≤ 1255520)
    (cubeOK : c.testBit i=false → (¬IsSquare (r+2*i)) ∧ ∀p : Nat, p.Prime → ¬p^3 ∣ r+2*i) :
    eligibleB (r+2*i) (f+i) := by
  induction fuel generalizing bits with
  | zero => simp [checkSelected] at h; simp [h] at bit
  | succ k ih =>
    by_cases bz : bits=0
    · simp [bz] at bit
    simp only [checkSelected,bz,↓reduceIte,Bool.and_eq_true,Bool.or_eq_true] at h
    by_cases he : i=bits.log2
    · subst i
      rcases h.1 with good|fallback
      · simp only [Bool.not_eq_true',bne_iff_ne] at good
        have c := cubeOK good.1
        exact cube_good hr hf c.1 c.2 good.2
      · simp only [bne_iff_ne,beq_iff_eq] at fallback
        obtain ⟨⟨ok,d3⟩,gz⟩ := fallback
        exact ⟨(supportOfSquare_spec _ 3 Nat.prime_three (by omega) hu ok).mp (Nat.dvd_of_mod_eq_zero d3),
          (effective_coprime _ _ (by omega) hu ok).mp gz⟩
    · apply ih h.2
      simp [Nat.testBit_xor,bit,Nat.testBit_two_pow_of_ne (Ne.symm he)]


end A355269

/- Period355 -/
namespace A355269
def fiveMask : Nat := 0x1024090240902409024090240902409024090240902409024090240902409024090
private theorem fiveMask_at {j : Nat} (hj : j<265) (hm : j%10=4 ∨ j%10=7) : fiveMask.testBit j=true := by
  have all : ∀ n : Fin 265, (n.val%10=4 ∨ n.val%10=7) → fiveMask.testBit n.val=true := by decide +kernel
  exact all ⟨j,hj⟩ hm

theorem fiveMask_sound {f i : Nat} (fp : 0 < f) (hi : i<256)
    (hoz : (fiveMask >>> (f%10)).testBit i=false) : normZ (f+i)%5≠0 := by
  rw [Nat.testBit_shiftRight] at hoz
  intro h
  have h₁ : (f%10+i)%10=4 ∨ (f%10+i)%10=7 := by
    rw [Nat.mod_add_mod]
    dsimp [normZ] at h
    have hx := Nat.mod_add_div (f+i) 10
    have hy := Nat.mod_lt (f+i) (by decide : 0<10)
    generalize ht : (f+i)%10=t at *
    interval_cases t <;> omega
  have := fiveMask_at (j:=f%10+i) (by omega) h₁
  simp_all
end A355269

/- MaskStep355 -/
namespace A355269
theorem cube_dvd_count {r : ℕ} (rp : 1 < r) (sq : ¬IsSquare r)
    (cube : ∀p : ℕ, p.Prime → ¬p^3 ∣ r) (q : ℕ) (qp : q.Prime) :
    q ∣ (r^2).divisors.card ↔ q=3 ∨ q=5 ∧ ¬Squarefree r := by
  have rn : r≠0 := by omega
  have count (q : ℕ) (hq : q.Prime) :
      q ∣ (r^2).divisors.card ↔ ∃ p ∈ r.primeFactors, q ∣ 2*r.factorization p+1 := by
    rw [Nat.card_divisors (pow_ne_zero _ rn),hq.prime.dvd_finsetProd_iff]
    simp only [Nat.primeFactors_pow _ (by decide : 2≠0),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
  have exp12 (p : ℕ) (hp : p∈r.primeFactors) : r.factorization p=1 ∨ r.factorization p=2 := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have low : 1 ≤ r.factorization p := (pp.pow_dvd_iff_le_factorization rn).mp (by simpa using pd : p^1 ∣ r)
    have top : ¬ 3 ≤ r.factorization p := fun h =>
      cube p pp ((Nat.Prime.pow_dvd_iff_le_factorization pp rn).mpr h)
    omega
  have one : ∃p∈r.primeFactors, r.factorization p=1 := by
    by_contra! no
    apply sq
    rw [←Nat.prod_factorization_pow_eq_self rn]
    apply Finset.isSquare_prod
    intro p pw
    have mem : p∈r.primeFactors := by simpa using pw
    have h := (exp12 p mem).resolve_left (no p mem)
    rw [h]; exact ⟨p,pow_two p⟩
  obtain ⟨p,pp,pe⟩ := one
  have pfive : Nat.Prime 5 := by decide
  constructor
  · intro hd
    obtain ⟨v,vm,vd⟩ := (count q qp).mp hd
    have ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp vm
    rcases exp12 v vm with x|x <;> rw [x] at vd
    · exact Or.inl (((Nat.dvd_prime Nat.prime_three).mp vd).resolve_left qp.ne_one)
    · refine Or.inr ⟨((Nat.dvd_prime pfive).mp vd).resolve_left qp.ne_one,?_⟩
      intro sf
      have := Nat.factorization_eq_one_of_squarefree sf prime dvd
      omega
  · rintro (rfl|⟨rfl,non⟩)
    · exact (count 3 qp).mpr ⟨p,pp,by rw [pe]⟩
    · rw [Nat.squarefree_iff_factorization_le_one rn] at non
      push_neg at non
      obtain ⟨v,vw⟩ := non
      have vm : v∈r.primeFactors := by
        rw [←Nat.support_factorization, Finsupp.mem_support_iff];omega
      have x := exp12 v vm
      have ex : r.factorization v=2 := by omega
      exact (count 5 qp).mpr ⟨v,vm,by rw [ex]⟩

def maskStep (lo len sqbits cubits : ℕ) (s : State) : Option State :=
  if lo ≤ s.root && s.root%2==1 && 1 < s.root && s.root ≤ 1255520 && s.root < lo+2*len &&
      !cubits.testBit ((s.root-lo)/2) then
    let d := if sqbits.testBit ((s.root-lo)/2) then 15 else 3
    (candidate s d).map (advance s)
  else stepQuick s

theorem maskStep_sound {lo len sqbits cubits : ℕ} {s t : State}
    (loOdd : lo%2=1)
    (sqs : ∀ i, i < len → 1 < lo+2*i → lo+2*i ≤ 1255520 → (sqbits.testBit i=false ↔ Squarefree (lo+2*i)))
    (cs : ∀ i, i < len → 1 < lo+2*i → lo+2*i ≤ 1255520 → cubits.testBit i=false →
      (¬IsSquare (lo+2*i)) ∧ ∀p : ℕ, p.Prime → ¬p^3 ∣ lo+2*i)
    (h : maskStep lo len sqbits cubits s=some t) : run 1 s=some t := by
  unfold maskStep at h
  split at h
  next good =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at good
    obtain ⟨⟨⟨⟨⟨lole,odd⟩,rp⟩,rb⟩,ub⟩,mask⟩ := good
    let i := (s.root-lo)/2
    have ix : lo+2*i=s.root := by dsimp [i];omega
    have il : i < len := by dsimp [i];omega
    have sf := sqs i il (by omega) (by omega)
    have cf := cs i il (by omega) (by omega) mask
    rw [ix] at sf cf
    let d : ℕ := if sqbits.testBit i then 15 else 3
    have dn : d≠0 := by dsimp [d];split <;> decide
    have kernelCount := (exact_count_pos s.root (by omega) rb).ne'
    have co : factorGcd 24 s.root 1=(s.root^2).divisors.card := by
      rw [factorGcd_eq] at kernelCount ⊢
      simpa using factorWeight_sound 2 24 s.root 1 (by omega) rb kernelCount
    have primes (q : ℕ) (qp : q.Prime) : q ∣ d ↔ q ∣ (s.root^2).divisors.card := by
      rw [cube_dvd_count rp cf.1 cf.2 q qp]
      cases hm : sqbits.testBit i
      · simp only [hm,true_iff] at sf
        simp [d,hm,sf, Nat.dvd_prime Nat.prime_three,qp.ne_one]
      · have ns : ¬Squarefree s.root := by intro hh;have := sf.mpr hh;simp_all
        simp only [d,hm,↓reduceIte,ns,not_false_eq_true,and_true]
        rw [show 15=3*5 by decide, qp.dvd_mul]
        simp [Nat.dvd_prime Nat.prime_three,Nat.dvd_prime (by decide : Nat.Prime 5),qp.ne_one]
    have eq := candidate_congr s dn kernelCount (fun z => by
      rw [co,←not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
      exact exists_congr (fun q => and_congr_right (fun qp => and_congr_left (fun _ => primes q qp))))
    have st : step s=some t := by rw [step_eq_map,←eq];exact h
    simpa [run,st]
  next => exact runQuick_sound (by simp [runQuick,h])
end A355269

/- EventMask355 -/
namespace A355269
private def fUnion (fn : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => fUnion fn j ||| fn j
private theorem fUnion_has {fn : ℕ→ℕ} {j i n : ℕ} (hj : j < n) (hb : (fn j).testBit i=true) :
    (fUnion fn n).testBit i=true := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [fUnion,Nat.testBit_or]
    by_cases h : j=k
    · subst j;simp [hb]
    · simp [ih (by omega)]

def markF (st span t : Nat) : Nat :=
  let z := t*t/2
  let f := z-z/3
  if (t*t)%2=0 && z%3!=0 && st ≤ f && f < st+span then 2^(f-st) else 0

def eventMask (st span : Nat) : Nat :=
  let a := (2*normZ st).sqrt
  let b := (2*normZ (st+span)).sqrt
  fUnion (fun j => markF st span (a+j)) (b+1-a)

theorem eventMask_sound {st span i : Nat} (hp : 0 < st+i) (hi : i < span)
    (bit : (eventMask st span).testBit i=false) :
    (2*normZ (st+i)).sqrt*(2*normZ (st+i)).sqrt≠2*normZ (st+i) := by
  intro eq
  let t := (2*normZ (st+i)).sqrt
  let a := (2*normZ st).sqrt
  let b := (2*normZ (st+span)).sqrt
  have low : a ≤ t := Nat.sqrt_le_sqrt (by dsimp [normZ];omega)
  have high : t ≤ b := Nat.sqrt_le_sqrt (by dsimp [normZ];omega)
  have hk : a+(t-a)=t := by omega
  have ok : t*t/2=normZ (st+i) := by change (2*normZ (st+i)).sqrt*(2*normZ (st+i)).sqrt/2=_;rw [eq];omega
  have par : (t*t)%2=0 := by change ((2*normZ (st+i)).sqrt*(2*normZ (st+i)).sqrt)%2=0;rw [eq];omega
  have z3 : normZ (st+i)%3≠0 := by dsimp [normZ];omega
  have j : normZ (st+i)-normZ (st+i)/3=st+i := by dsimp [normZ];omega
  have flag : (eventMask st span).testBit i=true := by
    unfold eventMask
    apply fUnion_has (j:=t-a) (by change t-a < b+1-a;omega)
    change (markF st span (a+(t-a))).testBit i = true
    rw [hk]
    simp [markF,ok,par,z3,j,Nat.add_lt_add_left hi]
  simp_all

def freeSquares (st span mask f k : Nat) : Bool :=
  st ≤ f && f+k ≤ st+span && (mask >>> (f-st)) % (2^k)==0

theorem freeSquares_sound {st span mask f k : Nat}
    (hm : ∀ i,0 < st+i → i < span → mask.testBit i=false →
      (2*normZ (st+i)).sqrt*(2*normZ (st+i)).sqrt≠2*normZ (st+i))
    (hp : 0 < f) (ok : freeSquares st span mask f k=true) {i : Nat} (hi : i < k) :
    (2*normZ (f+i)).sqrt*(2*normZ (f+i)).sqrt≠2*normZ (f+i) := by
  simp only [freeSquares,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨lower,upper⟩,zero⟩ := ok
  have bit : ((mask >>> (f-st)) % (2^k)).testBit i=false := by simp [zero]
  have clean : mask.testBit (f-st+i)=false := by simpa [hi] using bit
  have eq : st+(f-st+i)=f+i := by omega
  simpa [eq] using hm (f-st+i) (by omega) (by omega) clean


end A355269

/- Pair355 -/
namespace A355269

theorem cube_step_eq {s : State} {mark : Bool} (rp : 1 < s.root) (rb : s.root ≤ 1255520)
    (sf : mark=false ↔ Squarefree s.root)
    (cf : (¬IsSquare s.root) ∧ ∀p : ℕ, p.Prime → ¬p^3 ∣ s.root) :
    step s=(candidate s (if mark then 15 else 3)).map (advance s) := by
  let d : ℕ := if mark then 15 else 3
  have dn : d≠0 := by dsimp [d];split <;> decide
  have kernelCount := (exact_count_pos s.root (by omega) rb).ne'
  have co : factorGcd 24 s.root 1=(s.root^2).divisors.card := by
    rw [factorGcd_eq] at kernelCount ⊢
    simpa using factorWeight_sound 2 24 s.root 1 (by omega) rb kernelCount
  have primes (q : ℕ) (qp : q.Prime) : q ∣ d ↔ q ∣ (s.root^2).divisors.card := by
    rw [cube_dvd_count rp cf.1 cf.2 q qp]
    cases hm : mark
    · simp only [hm,true_iff] at sf
      simp [d,hm,sf, Nat.dvd_prime Nat.prime_three,qp.ne_one]
    · have ns : ¬Squarefree s.root := by intro hh;have := sf.mpr hh;simp_all
      simp only [d,hm,↓reduceIte,ns,not_false_eq_true,and_true]
      rw [show 15=3*5 by decide, qp.dvd_mul]
      simp [Nat.dvd_prime Nat.prime_three,Nat.dvd_prime (by decide : Nat.Prime 5),qp.ne_one]
  have eq := candidate_congr s dn kernelCount (fun z => by
    rw [co,←not_iff_not,Nat.Prime.not_coprime_iff_dvd,Nat.Prime.not_coprime_iff_dvd]
    exact exists_congr (fun q => and_congr_right (fun qp => and_congr_left (fun _ => primes q qp))))
  rw [step_eq_map,←eq]

def swapMid (s : State) : State := ⟨s.root+2,s.root+2,s.normalFront,2,s.thirdFront,s.thirdBits⟩

private theorem norm_properties {f : Nat} (hf : 0 < f) :
    0 < normZ f ∧ normZ f%3≠0 ∧ normZ f - normZ f/3=f := by dsimp [normZ];omega

private theorem swap_five {f : Nat} (hp : 0 < f) (h : normZ f%5=0) : normZ (f+1)%5≠0 := by
  dsimp [normZ] at *
  have ha := Nat.mod_add_div f 10
  have hb := Nat.mod_lt f (by decide : 0<10)
  generalize hq : f%10=q at *
  interval_cases q <;> omega

private theorem gcd_fifteen {z : Nat} (h3 : z%3≠0) (h5 : z%5≠0) : Nat.gcd 15 z=1 := by
  change Nat.Coprime (3*5) z
  rw [Nat.coprime_mul_iff_left]
  exact ⟨Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => h3 (Nat.mod_eq_zero_of_dvd h)),
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h => h5 (Nat.mod_eq_zero_of_dvd h))⟩

theorem pair_run {s : State} (root : s.root=s.oddRoot) (bits : s.normalBits=0) (fp : 0 < s.normalFront)
    (ea : step s=(candidate s 15).map (advance s))
    (eb : step (swapMid s)=(candidate (swapMid s) 3).map (advance (swapMid s)))
    (five : normZ s.normalFront%5=0)
    (ns : ∀i<2,(2*normZ (s.normalFront+i)).sqrt*(2*normZ (s.normalFront+i)).sqrt≠2*normZ (s.normalFront+i)) :
    run 2 s=some (jump s 2) := by
  let f := s.normalFront
  have hp : 0 < f := fp
  have g := norm_properties hp
  have h := norm_properties (show 0 < f+1 by omega)
  have bad : Nat.gcd 15 (normZ f)≠1 := by
    have dvd : 5∣Nat.gcd 15 (normZ f) := Nat.dvd_gcd (by decide) (Nat.dvd_of_mod_eq_zero five)
    omega
  have good := gcd_fifteen h.2.1 (swap_five hp five)
  have g3 : Nat.gcd 3 (normZ f)=1 := Nat.prime_three.coprime_iff_not_dvd.mpr
    (fun hd => g.2.1 (Nat.mod_eq_zero_of_dvd hd))
  have chooseA : firstAvailable true 15 600 s.normalFront s.normalBits=normZ (f+1) := by
    rw [bits]
    change firstAvailable true 15 (598+1+1) f 0 = _
    rw [firstAvailable]
    change (if _ then _ else _) = _
    simp only [Nat.zero_mod,beq_iff_eq,decide_true,Bool.true_and]
    rw [if_neg (by simpa [normZ] using bad)]
    change firstAvailable true 15 (598+1) (f+1) 0 = _
    rw [firstAvailable]
    simp [normZ] at good ⊢
    intro w;exact False.elim (w good)
  have chooseB : firstAvailable true 3 600 (swapMid s).normalFront (swapMid s).normalBits=normZ f := by
    change firstAvailable true 3 (599+1) f 2=_
    rw [firstAvailable]
    simp [normZ] at g3 ⊢
    intro w;exact False.elim (w g3)
  have ca : candidate s 15=some (normZ (f+1)) := by simp [candidate,chooseA,h.1.ne']
  have cb : candidate (swapMid s) 3=some (normZ f) := by simp [candidate,chooseB,g.1.ne']
  have n0 : (2*normZ f).sqrt*(2*normZ f).sqrt≠2*normZ f := by simpa [f] using ns 0 (by decide)
  have n1 : (2*normZ (f+1)).sqrt*(2*normZ (f+1)).sqrt≠2*normZ (f+1) := ns 1 (by decide)
  have a1 : advance s (normZ (f+1))=swapMid s := by
    simp [advance,n1,h.2.1,h.2.2,swapMid,root,bits,f,insertFront]
    decide
  have a2 : advance (swapMid s) (normZ f)=jump s 2 := by
    simp [advance,n0,g.2.1,g.2.2,swapMid,root,bits,f,insertFront,jump]
    decide
  rw [ca,Option.map_some,a1] at ea
  rw [cb,Option.map_some,a2] at eb
  simp [run,ea,eb]
end A355269

/- PairMask355 -/
namespace A355269
def removeBits (x y : Nat) : Nat := x ^^^ (x &&& y)
theorem removeBits_at (x y i : Nat) :
    (removeBits x y).testBit i=(x.testBit i && !y.testBit i) := by
  rw [removeBits,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> rfl

def pairBits (b c f k : Nat) : Nat :=
  (removeBits (b &&& (fiveMask >>> (f%10))) (c ||| ((b ||| c) >>> 1))) % (2^(k-1))

theorem pairBits_at {b c f k i : Nat} (hf : 0 < f) (hk : k ≤ 256)
    (h : (pairBits b c f k).testBit i=true) :
    i+1 < k ∧ b.testBit i=true ∧ normZ (f+i)%5=0 ∧ c.testBit i=false ∧ b.testBit (i+1)=false ∧ c.testBit (i+1)=false := by
  simp only [pairBits,Nat.testBit_mod_two_pow,removeBits_at,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_true_eq] at h
  obtain ⟨hi,⟨hb,fi⟩,cc,bc⟩ := h
  have hbnd : i<256 := by omega
  have bq : f%10+i<265 := by omega
  have rv : ∀ n : Fin 265, fiveMask.testBit n.val=true → (n.val%10=4 ∨ n.val%10=7) := by decide +kernel
  have ok := rv ⟨f%10+i,bq⟩ fi
  change (f%10+i)%10=4 ∨ (f%10+i)%10=7 at ok
  rw [Nat.mod_add_mod] at ok
  refine ⟨by omega,hb,?_,cc,?_,?_⟩
  · dsimp [normZ]
    have hx := Nat.mod_add_div (f+i) 10
    rcases ok with h|h <;> omega
  · simpa [Nat.add_comm] using bc.1
  · simpa [Nat.add_comm] using bc.2
end A355269

/- Segment355 -/
namespace A355269
private theorem seg_append {n m : Nat} {s u t : State} (h : run n s=some u) (g : run m u=some t) :
    run (n+m) s=some t := by
  induction n generalizing s with
  | zero => simp [run] at h;subst u;simpa using g
  | succ n ih =>
    rw [Nat.succ_add,run]
    cases e : step s with
    | none => simp [run,e] at h
    | some v => exact ih (by simpa [run,e] using h)

theorem segment_combine (s : State) (k : Nat) (root : s.root=s.oddRoot) (bits : s.normalBits=0)
    (rule : ∀i < k, (step (jump s i)=some (jump s (i+1))) ∨
      (i+1 < k ∧ run 2 (jump s i)=some (jump s (i+2)))) : run k s=some (jump s k) := by
  have f (n : Nat) : ∀i, i+n=k → run n (jump s i)=some (jump s k) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i eq
      by_cases zero : n=0
      · subst n;simp_all [run]
      rcases rule i (by omega) with one|⟨room,two⟩
      · have next := ih (n-1) (by omega) (i+1) (by omega)
        have st : run 1 (jump s i)=some (jump s (i+1)) := by simp [run,one]
        have out := seg_append st next
        simpa [show 1+(n-1)=n by omega] using out
      · have next := ih (n-2) (by omega) (i+2) (by omega)
        have out := seg_append two next
        simpa [show 2+(n-2)=n by omega] using out
  have sj : jump s 0=s := by cases s;simp_all [jump]
  simpa [sj] using f k 0 (by omega)
end A355269

/- PairEvent355 -/
namespace A355269
def pEvent (st span events lo len mask cubes : Nat) : Nat → Nat → State → Option State
  | 0,_,s => some s
  | m+1,pack,s => do
    let k := pack%256
    if k=0 then
      let t ← maskStep lo len mask cubes s
      pEvent st span events lo len mask cubes m (pack/256) t
    else
      if s.normalBits ≠ 0 || s.oddRoot≠s.root || !(lo ≤ s.root) || s.root%2 != 1 || s.root ≤ 1 || s.normalFront=0 || s.root+2*k>1255520 || s.root+2*k>lo+2*len then none else
      let b := (mask >>> ((s.root-lo)/2)) % (2^k)
      let c := cubes >>> ((s.root-lo)/2)
      let trouble := removeBits (b &&& (c ||| (fiveMask >>> (s.normalFront%10)))) (pairBits b c s.normalFront k)
      if !checkSelected s.root s.normalFront c k trouble || !freeSquares st span events s.normalFront k then none else
      let u := s.root+2*k
      pEvent st span events lo len mask cubes m (pack/256) ⟨u,u,s.normalFront+k,0,s.thirdFront,s.thirdBits⟩

private theorem pairAppend (n m : Nat) (s : State) :
    run (n+m) s=(run n s).bind (run m) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step s with | none => rfl | some t => exact ih t

theorem pEvent_sound {st span events lo len mask cubes m pack : Nat} {s t : State} (loOdd : lo%2=1)
    (maskOK : ∀ i, i < len → 1 < lo+2*i → lo+2*i ≤ 1255520 → (mask.testBit i=false ↔ Squarefree (lo+2*i)))
    (cubeOK : ∀ i, i < len → 1 < lo+2*i → lo+2*i ≤ 1255520 → cubes.testBit i=false → (¬IsSquare (lo+2*i)) ∧ ∀p : Nat, p.Prime → ¬p^3 ∣ lo+2*i)
    (ev : ∀ i,0 < st+i → i < span → events.testBit i=false →
      (2*normZ (st+i)).sqrt*(2*normZ (st+i)).sqrt≠2*normZ (st+i))
    (h : pEvent st span events lo len mask cubes m pack s=some t) : run (scheduleLen m pack) s=some t := by
  induction m generalizing s pack with
  | zero => exact h
  | succ m ih =>
    simp only [pEvent] at h
    split at h
    next kz =>
      cases he : maskStep lo len mask cubes s with
      | none => simp [he] at h
      | some v =>
        have old : run 1 s=some v := maskStep_sound loOdd maskOK cubeOK he
        simp only [he] at h
        simpa [scheduleLen,kz,pairAppend,old] using ih h
    next kn =>
      split at h <;> try contradiction
      rename_i guards
      split at h <;> try contradiction
      rename_i goods
      simp at guards goods
      obtain ⟨⟨⟨⟨⟨⟨⟨bits,same⟩,lole⟩,odd⟩,rootp⟩,fp⟩,ub⟩,lengthOK⟩ := guards
      let k := pack%256
      have kp : 0 < k := Nat.pos_of_ne_zero kn
      have rooteq : lo+2*((s.root-lo)/2)=s.root := by omega
      let off := (s.root-lo)/2
      let b := (mask >>> off)%(2^k)
      let c := cubes >>> off
      let swaps := pairBits b c s.normalFront k
      have bound (i : Nat) (hi : i < k) : 1 < s.root+2*i ∧ s.root+2*i ≤ 1255520 ∧ off+i < len := by
        dsimp [k] at hi
        dsimp [off]
        omega
      have sx (i : Nat) (hi : i < k) : b.testBit i=false ↔ Squarefree (s.root+2*i) := by
        have u := bound i hi
        have ix : lo+2*(off+i)=s.root+2*i := by dsimp [off];omega
        dsimp [b];simp [hi]
        simpa only [ix] using maskOK (off+i) u.2.2 (by omega) (by omega)
      have cx (i : Nat) (hi : i < k) (clean : c.testBit i=false) :
          (¬IsSquare (s.root+2*i)) ∧ ∀p : Nat, p.Prime → ¬p^3∣s.root+2*i := by
        have u := bound i hi
        have ix : lo+2*(off+i)=s.root+2*i := by dsimp [off];omega
        dsimp [c] at clean
        rw [Nat.testBit_shiftRight] at clean
        simpa only [ix] using cubeOK (off+i) u.2.2 (by omega) (by omega) clean
      have nsq {i : Nat} (hi : i < k) := freeSquares_sound ev (by omega : 0 < s.normalFront) goods.2 hi
      have good (i : Nat) (hi : i < k) (sw : swaps.testBit i=false) : eligibleB (s.root+2*i) (s.normalFront+i) := by
        cases hb : b.testBit i
        · exact squarefree_good (bound i hi).1 ((sx i hi).mp hb) (by omega)
        · by_cases tr : (c ||| (fiveMask >>> (s.normalFront%10))).testBit i=true
          · apply selected_sound goods.1 _ (bound i hi).1 (by omega) (bound i hi).2.1 (cx i hi)
            change (removeBits (b &&& (c ||| (fiveMask >>> (s.normalFront%10)))) swaps).testBit i=true
            rw [removeBits_at,Nat.testBit_and,hb,tr,sw];rfl
          · simp only [Nat.testBit_or, Bool.or_eq_true,not_or] at tr
            obtain ⟨nonsq,cfree⟩ := cx i hi (by simpa using tr.1)
            exact cube_good (bound i hi).1 (by omega) nonsq cfree (fiveMask_sound (by omega)
              (by dsimp [k] at hi;omega) (by simpa using tr.2))
      have reg : run k s=some (jump s k) := by
        apply segment_combine _ _ same.symm bits
        intro i hi
        cases sw : swaps.testBit i
        · left
          have ⟨dv,cp⟩ := good i hi sw
          have qq := regular_step (s:=jump s i) rfl rfl (by dsimp [jump];omega)
            (by dsimp [jump];omega) (bound i hi).2.1 dv cp (nsq hi)
          convert qq using 2 <;> simp [jump] <;> omega
        · obtain ⟨room,hs,five,hc,hs2,hc2⟩ := pairBits_at (by omega : 0 < s.normalFront)
              (by dsimp [k];omega : k ≤ 256) sw
          right
          refine ⟨room,?_⟩
          have aa := cube_step_eq (s:=jump s i) (mark:=true) (bound i hi).1 (bound i hi).2.1
            (by simpa only [hs,jump] using sx i hi) (cx i hi hc)
          have id : s.root+2*(i+1)=s.root+2*i+2 := by omega
          have bb := cube_step_eq (s:=swapMid (jump s i)) (mark:=false)
            (by change 1 < s.root+2*i+2;omega)
            (by change s.root+2*i+2 ≤ 1255520; rw [←id];exact (bound (i+1) room).2.1)
            (by simpa only [hs2,id,swapMid,jump] using sx (i+1) room)
            (by simpa only [id,swapMid,jump] using cx (i+1) room hc2)
          have pair := pair_run (s:=jump s i) rfl rfl (by dsimp [jump];omega) aa bb five (by
            intro j hj
            simpa [jump,Nat.add_assoc] using nsq (show i+j < k by omega))
          convert pair using 2 <;> simp [jump] <;> omega
      change pEvent st span events lo len mask cubes m (pack/256) (jump s k)=some t at h
      have tail := ih h
      change run (max 1 k + scheduleLen m (pack/256)) s=some t
      rw [Nat.max_eq_right kp,pairAppend,reg,Option.bind_some]
      exact tail
end A355269

/- CertBothPairEvent355 -/
namespace A355269
theorem checkedBothPairEvent {st span lo len m pack n : Nat} {s t : State}
    (hodd : lo%2=1) (hl : scheduleLen m pack=n)
    (h : pEvent st span (eventMask st span) lo len (fastSquareMask lo len) (fastCubeMask lo len) m pack s=some t) : run n s=some t := by
  rw [←hl]
  apply pEvent_sound (st:=st) (span:=span) (lo:=lo) (len:=len) (m:=m) (pack:=pack) (s:=s) (t:=t) (events:=eventMask st span) (mask:=fastSquareMask lo len) (cubes:=fastCubeMask lo len) hodd _ (fun _ hi hp hb hm => fastCubeMask_sound hodd hi hp hb hm) (fun _ hp hi bit => eventMask_sound (st:=st) (span:=span) hp hi bit) h
  intro i hi hp hb
  refine ⟨fastSquareMask_sound hodd hi hp hb,?_⟩
  intro sf
  cases hm : (fastSquareMask lo len).testBit i
  · rfl
  · exact False.elim (fastSquareMask_true hm sf)
end A355269

/- CertBoth628226 -/
namespace A355269

theorem run_add (n m : Nat) (s : State) :
    run (n+m) s = (run n s).bind (run m) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step s with
    | none => rfl
    | some t => exact ih t

theorem mergeRuns {n m : Nat} {s t u : State} (h : run n s = some t)
    (h' : run m t = some u) : run (n+m) s = some u := by
  rw [run_add,h]
  exact h'


def st0 : State := ⟨0x1,0x1,0x1,0x0,0x1,0x0⟩
def st2048 : State := ⟨0xfc9,0xfc9,0x7d6,0x0,0x2c,0x0⟩
def st4096 : State := ⟨0x1fb1,0x6e,0xfc3,0x0,0x3c,0xe⟩
def st6144 : State := ⟨0x2fa1,0x2fa1,0x17b4,0x0,0x46,0x3de⟩
def st8192 : State := ⟨0x3f93,0x3f93,0x1fab,0x0,0x4b,0x7bde⟩
def st10240 : State := ⟨0x4f85,0x4f85,0x27a1,0x0,0x55,0x7bde⟩
def st12288 : State := ⟨0x5f79,0x5f79,0x2f99,0x0,0x5a,0x77bde⟩
def st14336 : State := ⟨0x6f6f,0x6f6f,0x378f,0x0,0x5a,0x13def7bde⟩
def st16384 : State := ⟨0x7f65,0x7f65,0x3f89,0x0,0x64,0x5ef7bde⟩
def st18432 : State := ⟨0x8f5d,0x8f5d,0x477f,0x0,0x69,0x1bdef7bde⟩
def st20480 : State := ⟨0x9f55,0x9f55,0x4f79,0x0,0x69,0xf7bdef7bde⟩
def st22528 : State := ⟨0xaf4d,0xaf4d,0x5770,0x0,0x73,0x77bdef7bde⟩
def st24576 : State := ⟨0xbf45,0xbf45,0x5f69,0x0,0x73,0xdef7bdef7bde⟩
def st26624 : State := ⟨0xcf3d,0xcf3d,0x6764,0x0,0x78,0xdef7bdef7bde⟩
def st28672 : State := ⟨0xdf35,0xdf35,0x6f5d,0x0,0x78,0x17bdef7bdef7bde⟩
def st30720 : State := ⟨0xef2f,0xef2f,0x7758,0x0,0x7d,0x17bdef7bdef7bde⟩
def st32768 : State := ⟨0xff29,0xff29,0x7f52,0x0,0x7d,0xef7bdef7bdef7bde⟩
def st34816 : State := ⟨0x10f21,0x10f21,0x874d,0x0,0x82,0xef7bdef7bdef7bde⟩
def st36864 : State := ⟨0x11f1d,0x11f1d,0x8f48,0x0,0x82,0x3def7bdef7bdef7bde⟩
def st38912 : State := ⟨0x12f15,0x12f15,0x9744,0x0,0x82,0x7bdef7bdef7bdef7bde⟩
def st40960 : State := ⟨0x13f11,0x13f11,0x9f3f,0x0,0x87,0x7bdef7bdef7bdef7bde⟩
def st43008 : State := ⟨0x14f09,0x14f09,0xa73b,0x0,0x8c,0x1bdef7bdef7bdef7bfe⟩
def st45056 : State := ⟨0x15f03,0x15f03,0xaf35,0x0,0x8c,0xf7bdef7bdef7bdef7bfe⟩
def st47104 : State := ⟨0x16efb,0x16efb,0xb731,0x0,0x8c,0xef7bdef7bdef7bdef7ffe⟩
def st49152 : State := ⟨0x17ef5,0x17ef5,0xbf2c,0x0,0x8c,0x3def7bdef7bdef7bdef7ffe⟩
def st51200 : State := ⟨0x18ef1,0x18ef1,0xc728,0x0,0x8c,0x7bdef7bdef7bdef7bdef7ffe⟩
def st53248 : State := ⟨0x19eeb,0x19eeb,0xcf23,0x0,0x8c,0xf7bdef7bdef7bdef7bdeffffe⟩
def st55296 : State := ⟨0x1aee5,0x1aee5,0xd71e,0x0,0x8c,0x5ef7bdef7bdef7bdef7bdeffffe⟩
def st57344 : State := ⟨0x1bee1,0x1bee1,0xdf1b,0x0,0x8c,0x3def7bdef7bdef7bdef7bdeffffe⟩
def st59392 : State := ⟨0x1cedd,0x1cedd,0xe718,0x0,0xa0,0x1bdef7bdef7bdef7bdef7bde⟩
def st61440 : State := ⟨0x1ded7,0x1ded7,0xef13,0x0,0xa0,0x77bdef7bdef7bdef7bdef7bde⟩
def st63488 : State := ⟨0x1eed3,0x1eed3,0xf70e,0x0,0xa0,0x1ef7bdef7bdef7bdef7bdef7bde⟩
def st65536 : State := ⟨0x1fecd,0x1fecd,0xff0b,0x0,0xa0,0x1def7bdef7bdef7bdef7bdef7bde⟩
def st67584 : State := ⟨0x20ec9,0x20ec9,0x10708,0x0,0xa5,0x5ef7bdef7bdef7bdef7bdef7bde⟩
def st69632 : State := ⟨0x21ec5,0x21ec5,0x10f05,0x0,0xa5,0x3def7bdef7bdef7bdef7bdef7bde⟩
def st71680 : State := ⟨0x22ec1,0x22ec1,0x11702,0x0,0xa5,0x3bdef7bdef7bdef7bdef7bdef7bde⟩
def st73728 : State := ⟨0x23ebd,0x23ebd,0x11efe,0x0,0xa5,0x77bdef7bdef7bdef7bdef7bdef7bde⟩
def st75776 : State := ⟨0x24eb9,0x24eb9,0x126fc,0x0,0xaa,0x7bdef7bdef7bdef7bdef7bdef7bde⟩
def st77824 : State := ⟨0x25eb3,0x25eb3,0x12ef5,0x6,0xaa,0x2f7bdef7bdef7bdef7bdef7bdef7bde⟩
def st79872 : State := ⟨0x26ead,0x26ead,0x136f3,0x0,0xaa,0x5ef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st81920 : State := ⟨0x27ea9,0x27ea9,0x13eef,0x0,0xaf,0x1ef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st83968 : State := ⟨0x28ea5,0x28ea5,0x146e9,0x0,0xaf,0xbdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st86016 : State := ⟨0x29ea1,0x29ea1,0x14ee4,0x0,0xaf,0x37bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st88064 : State := ⟨0x2ae9d,0x2ae9d,0x156e0,0x0,0xb9,0xbdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st90112 : State := ⟨0x2be99,0x2be99,0x15ede,0x0,0xbe,0xdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st92160 : State := ⟨0x2ce95,0x2ce95,0x166dc,0x0,0xbe,0x3def7bdef7bdef7bdef7bdef7bdef7bde⟩
def st94208 : State := ⟨0x2de91,0x2de91,0x16ed7,0x0,0xc3,0x3def7bdef7bdef7bdef7bdef7bdef7bde⟩
def st96256 : State := ⟨0x2ee8d,0x2ee8d,0x176d4,0x0,0xc3,0x3bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st98304 : State := ⟨0x2fe89,0x2fe89,0x17ed2,0x0,0xc3,0x17bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st100352 : State := ⟨0x30e87,0x30e87,0x186cf,0x0,0xc3,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st102400 : State := ⟨0x31e83,0x31e83,0x18ecc,0x0,0xc3,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st104448 : State := ⟨0x32e7f,0x32e7f,0x196c9,0x0,0xc8,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st106496 : State := ⟨0x33e7b,0x33e7b,0x19ec5,0x0,0xc8,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st108544 : State := ⟨0x34e77,0x34e77,0x1a6c2,0x0,0xc8,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st110592 : State := ⟨0x35e73,0x35e73,0x1aebf,0x0,0xc8,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st112640 : State := ⟨0x36e6f,0x36e6f,0x1b6bc,0x0,0xc8,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st114688 : State := ⟨0x37e6d,0x37e6d,0x1beba,0x0,0xcd,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st116736 : State := ⟨0x38e69,0x38e69,0x1c6b6,0x0,0xcd,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st118784 : State := ⟨0x39e65,0x39e65,0x1ceb3,0x0,0xcd,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st120832 : State := ⟨0x3ae63,0x3ae63,0x1d6af,0x0,0xcd,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st122880 : State := ⟨0x3be5f,0x3be5f,0x1dead,0x0,0xcd,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st124928 : State := ⟨0x3ce5b,0x3ce5b,0x1e6ab,0x0,0xcd,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st126976 : State := ⟨0x3de57,0x3de57,0x1eea8,0x0,0xd2,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st129024 : State := ⟨0x3ee55,0x3ee55,0x1f6a6,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st131072 : State := ⟨0x3fe4f,0x3fe4f,0x1fea4,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st133120 : State := ⟨0x40e4d,0x40e4d,0x206a2,0x0,0xd2,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st135168 : State := ⟨0x41e49,0x41e49,0x20e9e,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st137216 : State := ⟨0x42e45,0x42e45,0x2169c,0x0,0xd2,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st139264 : State := ⟨0x43e43,0x43e43,0x21e98,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st141312 : State := ⟨0x44e3f,0x44e3f,0x22698,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st143360 : State := ⟨0x45e3d,0x45e3d,0x22e96,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st145408 : State := ⟨0x46e39,0x46e39,0x23693,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st147456 : State := ⟨0x47e35,0x47e35,0x23e92,0x0,0xd2,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st149504 : State := ⟨0x48e33,0x48e33,0x2468f,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st151552 : State := ⟨0x49e31,0x49e31,0x24e8c,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st153600 : State := ⟨0x4ae2d,0x4ae2d,0x25688,0x0,0xd2,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st155648 : State := ⟨0x4be29,0x4be29,0x25e85,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st157696 : State := ⟨0x4ce27,0x4ce27,0x26683,0x0,0xd2,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st159744 : State := ⟨0x4de25,0x4de25,0x26e82,0x0,0xd2,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st161792 : State := ⟨0x4ee21,0x4ee21,0x2767f,0x0,0xd2,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st163840 : State := ⟨0x4fe1d,0x4fe1d,0x27e7b,0x0,0xd2,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st165888 : State := ⟨0x50e1b,0x50e1b,0x28678,0x0,0xd2,0x4ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st167936 : State := ⟨0x51e19,0x51e19,0x28e75,0x0,0xd2,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st169984 : State := ⟨0x52e15,0x52e15,0x29673,0x0,0xd2,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st172032 : State := ⟨0x53e13,0x53e13,0x29e72,0x0,0xd2,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st174080 : State := ⟨0x54e11,0x54e11,0x2a66f,0x0,0xd2,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st176128 : State := ⟨0x55e0d,0x55e0d,0x2ae6c,0x0,0xd2,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st178176 : State := ⟨0x56e09,0x56e09,0x2b66b,0x0,0xd2,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st180224 : State := ⟨0x57e07,0x57e07,0x2be67,0x0,0xd2,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st182272 : State := ⟨0x58e05,0x58e05,0x2c666,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st184320 : State := ⟨0x59e01,0x59e01,0x2ce66,0x0,0xd2,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st186368 : State := ⟨0x5adff,0x5adff,0x2d663,0x0,0xf0,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st188416 : State := ⟨0x5bdfd,0x5bdfd,0x2de60,0x0,0xf0,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st190464 : State := ⟨0x5cdf9,0x5cdf9,0x2e65e,0x0,0xf0,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st192512 : State := ⟨0x5ddf7,0x5ddf7,0x2ee5b,0x0,0xf0,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st194560 : State := ⟨0x5edf5,0x5edf5,0x2f657,0x0,0xf0,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st196608 : State := ⟨0x5fdf1,0x5fdf1,0x2fe55,0x0,0xfa,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st198656 : State := ⟨0x60def,0x60def,0x30653,0x0,0xfa,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st200704 : State := ⟨0x61ded,0x61ded,0x30e51,0x0,0xfa,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st202752 : State := ⟨0x62de9,0x62de9,0x31650,0x0,0xfa,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st204800 : State := ⟨0x63de7,0x63de7,0x31e4d,0x0,0xfa,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st206848 : State := ⟨0x64de5,0x64de5,0x3264c,0x0,0xfa,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st208896 : State := ⟨0x65ddf,0x65ddf,0x32e4a,0x0,0xfa,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st210944 : State := ⟨0x66ddd,0x66ddd,0x33647,0x0,0xfa,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st212992 : State := ⟨0x67ddb,0x67ddb,0x33e45,0x0,0xff,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st215040 : State := ⟨0x68dd7,0x68dd7,0x34642,0x0,0xff,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st217088 : State := ⟨0x69dd5,0x69dd5,0x34e42,0x0,0xff,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st219136 : State := ⟨0x6add3,0x6add3,0x3563e,0x0,0xff,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st221184 : State := ⟨0x6bdd1,0x6bdd1,0x35e3d,0x0,0xff,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st223232 : State := ⟨0x6cdcf,0x6cdcf,0x3663b,0x0,0xff,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st225280 : State := ⟨0x6ddcb,0x6ddcb,0x36e39,0x0,0xff,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st227328 : State := ⟨0x6edc9,0x6edc9,0x37636,0x0,0x104,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st229376 : State := ⟨0x6fdc7,0x6fdc7,0x37e34,0x0,0x109,0x9ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st231424 : State := ⟨0x70dc3,0x70dc3,0x38632,0x0,0x109,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st233472 : State := ⟨0x71dc1,0x71dc1,0x38e2f,0x0,0x109,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st235520 : State := ⟨0x72dbf,0x72dbf,0x3962c,0x0,0x109,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st237568 : State := ⟨0x73dbd,0x73dbd,0x39e2b,0x0,0x109,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st239616 : State := ⟨0x74dbb,0x74dbb,0x3a628,0x0,0x109,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st241664 : State := ⟨0x75db7,0x75db7,0x3ae27,0x0,0x109,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st243712 : State := ⟨0x76db5,0x76db5,0x3b625,0x0,0x109,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st245760 : State := ⟨0x77db3,0x77db3,0x3be24,0x0,0x109,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st247808 : State := ⟨0x78db1,0x78db1,0x3c61f,0x0,0x10e,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st249856 : State := ⟨0x79daf,0x79daf,0x3ce1e,0x0,0x10e,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st251904 : State := ⟨0x7adab,0x7adab,0x3d61c,0x0,0x10e,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st253952 : State := ⟨0x7bda9,0x7bda9,0x3de1b,0x0,0x10e,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st256000 : State := ⟨0x7cda7,0x7cda7,0x3e619,0x0,0x10e,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st258048 : State := ⟨0x7dda5,0x7dda5,0x3ee18,0x0,0x10e,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st260096 : State := ⟨0x7eda3,0x7eda3,0x3f617,0x0,0x10e,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st262144 : State := ⟨0x7fda1,0x7fda1,0x3fe13,0x0,0x10e,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st264192 : State := ⟨0x80d9f,0x80d9f,0x40613,0x0,0x10e,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st266240 : State := ⟨0x81d9b,0x81d9b,0x40e10,0x0,0x10e,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st268288 : State := ⟨0x82d99,0x82d99,0x4160e,0x0,0x113,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st270336 : State := ⟨0x83d97,0x83d97,0x41e0c,0x0,0x113,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st272384 : State := ⟨0x84d95,0x84d95,0x4260b,0x0,0x113,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st274432 : State := ⟨0x85d93,0x85d93,0x42e0a,0x0,0x113,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st276480 : State := ⟨0x86d91,0x86d91,0x43607,0x0,0x113,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st278528 : State := ⟨0x87d8f,0x87d8f,0x43e06,0x0,0x113,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st280576 : State := ⟨0x88d8b,0x88d8b,0x44606,0x0,0x113,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st282624 : State := ⟨0x89d8b,0x89d8b,0x44e03,0x0,0x113,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st284672 : State := ⟨0x8ad87,0x8ad87,0x45601,0x0,0x113,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st286720 : State := ⟨0x8bd85,0x8bd85,0x45dfe,0x0,0x118,0x13bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st288768 : State := ⟨0x8cd83,0x8cd83,0x465fb,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st290816 : State := ⟨0x8dd81,0x8dd81,0x46dfa,0x0,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st292864 : State := ⟨0x8ed7f,0x8ed7f,0x475f9,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st294912 : State := ⟨0x8fd7d,0x8fd7d,0x47df7,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st296960 : State := ⟨0x90d7b,0x90d7b,0x485f6,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st299008 : State := ⟨0x91d77,0x91d77,0x48df2,0x0,0x118,0xadef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st301056 : State := ⟨0x92d77,0x92d77,0x495ef,0x2,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st303104 : State := ⟨0x93d73,0x93d73,0x49def,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st305152 : State := ⟨0x94d73,0x94d73,0x4a5ee,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st307200 : State := ⟨0x95d6f,0x95d6f,0x4adeb,0x0,0x118,0xb7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st309248 : State := ⟨0x96d6d,0x96d6d,0x4b5e8,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st311296 : State := ⟨0x97d6b,0x97d6b,0x4bde6,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st313344 : State := ⟨0x98d69,0x98d69,0x4c5e3,0x0,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st315392 : State := ⟨0x99d67,0x99d67,0x4cde2,0x0,0x118,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st317440 : State := ⟨0x9ad65,0x9ad65,0x4d5df,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st319488 : State := ⟨0x9bd63,0x9bd63,0x4dddd,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st321536 : State := ⟨0x9cd61,0x9cd61,0x4e5dc,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st323584 : State := ⟨0x9dd5f,0x9dd5f,0x4edda,0x2,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st325632 : State := ⟨0x9ed5d,0x9ed5d,0x4f5d9,0x0,0x118,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st327680 : State := ⟨0x9fd5b,0x9fd5b,0x4fdd7,0x0,0x118,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st329728 : State := ⟨0xa0d59,0xa0d59,0x505d5,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st331776 : State := ⟨0xa1d57,0xa1d57,0x50dd4,0x0,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st333824 : State := ⟨0xa2d55,0xa2d55,0x515d0,0x2,0x118,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st335872 : State := ⟨0xa3d53,0xa3d53,0x51dcf,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st337920 : State := ⟨0xa4d4f,0xa4d4f,0x525ce,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st339968 : State := ⟨0xa5d4f,0xa5d4f,0x52dcd,0x0,0x118,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st342016 : State := ⟨0xa6d4b,0xa6d4b,0x535cc,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st344064 : State := ⟨0xa7d4b,0xa7d4b,0x53dca,0x0,0x118,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st346112 : State := ⟨0xa8d47,0xa8d47,0x545c8,0x2,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st348160 : State := ⟨0xa9d47,0xa9d47,0x54dc9,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st350208 : State := ⟨0xaad43,0xaad43,0x555c8,0x0,0x118,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st352256 : State := ⟨0xabd43,0xabd43,0x55dc6,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st354304 : State := ⟨0xacd3f,0xacd3f,0x565c3,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st356352 : State := ⟨0xadd3f,0xadd3f,0x56dc1,0x2,0x118,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st358400 : State := ⟨0xaed3b,0xaed3b,0x575c1,0x0,0x118,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st360448 : State := ⟨0xafd3b,0xafd3b,0x57dc0,0x0,0x118,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st362496 : State := ⟨0xb0d39,0xb0d39,0x585be,0x0,0x118,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st364544 : State := ⟨0xb1d37,0xb1d37,0x58dbd,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st366592 : State := ⟨0xb2d35,0xb2d35,0x595bd,0x0,0x118,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st368640 : State := ⟨0xb3d33,0xb3d33,0x59dbb,0x0,0x118,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st370688 : State := ⟨0xb4d31,0xb4d31,0x5a5ba,0x0,0x118,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st372736 : State := ⟨0xb5d2f,0xb5d2f,0x5adb8,0x0,0x118,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st374784 : State := ⟨0xb6d2d,0xb6d2d,0x5b5b5,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st376832 : State := ⟨0xb7d2b,0xb7d2b,0x5bdb5,0x0,0x118,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st378880 : State := ⟨0xb8d29,0xb8d29,0x5c5b2,0x0,0x118,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st380928 : State := ⟨0xb9d27,0xb9d27,0x5cdae,0x2,0x136,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st382976 : State := ⟨0xbad25,0xbad25,0x5d5af,0x0,0x136,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st385024 : State := ⟨0xbbd23,0xbbd23,0x5ddad,0x0,0x136,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st387072 : State := ⟨0xbcd21,0xbcd21,0x5e5ac,0x0,0x136,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st389120 : State := ⟨0xbdd1f,0xbdd1f,0x5edab,0x0,0x136,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st391168 : State := ⟨0xbed1d,0xbed1d,0x5f5a9,0x0,0x136,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st393216 : State := ⟨0xbfd1b,0xbfd1b,0x5fda8,0x0,0x136,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st395264 : State := ⟨0xc0d19,0xc0d19,0x605a7,0x0,0x136,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st397312 : State := ⟨0xc1d17,0xc1d17,0x60da5,0x0,0x136,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st399360 : State := ⟨0xc2d17,0xc2d17,0x615a3,0x0,0x136,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st401408 : State := ⟨0xc3d13,0xc3d13,0x61da2,0x0,0x136,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st403456 : State := ⟨0xc4d13,0xc4d13,0x625a0,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st405504 : State := ⟨0xc5d0f,0xc5d0f,0x62d9e,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st407552 : State := ⟨0xc6d0f,0xc6d0f,0x6359d,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st409600 : State := ⟨0xc7d0d,0xc7d0d,0x63d9c,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bde⟩
def st411648 : State := ⟨0xc8d0b,0xc8d0b,0x6459a,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st413696 : State := ⟨0xc9d09,0xc9d09,0x64d99,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st415744 : State := ⟨0xcad07,0xcad07,0x65596,0x0,0x13b,0x2b7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st417792 : State := ⟨0xcbd05,0xcbd05,0x65d95,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st419840 : State := ⟨0xccd03,0xccd03,0x66594,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st421888 : State := ⟨0xcdd01,0xcdd01,0x66d93,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st423936 : State := ⟨0xcecff,0xcecff,0x67591,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st425984 : State := ⟨0xcfcff,0xcfcff,0x67d90,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st428032 : State := ⟨0xd0cfb,0xd0cfb,0x6858f,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfe⟩
def st430080 : State := ⟨0xd1cfb,0xd1cfb,0x68d8e,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st432128 : State := ⟨0xd2cf9,0xd2cf9,0x6958c,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st434176 : State := ⟨0xd3cf7,0xd3cf7,0x69d8b,0x0,0x13b,0x2bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st436224 : State := ⟨0xd4cf5,0xd4cf5,0x6a58a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st438272 : State := ⟨0xd5cf3,0xd5cf3,0x6ad89,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st440320 : State := ⟨0xd6cf1,0xd6cf1,0x6b588,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st442368 : State := ⟨0xd7cef,0xd7cef,0x6bd87,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st444416 : State := ⟨0xd8cef,0xd8cef,0x6c585,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st446464 : State := ⟨0xd9ceb,0xd9ceb,0x6cd83,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st448512 : State := ⟨0xdaceb,0xdaceb,0x6d581,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st450560 : State := ⟨0xdbce9,0xdbce9,0x6dd7f,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st452608 : State := ⟨0xdcce5,0xdcce5,0x6e57b,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st454656 : State := ⟨0xddce3,0xddce3,0x6ed7a,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st456704 : State := ⟨0xdece1,0xdece1,0x6f579,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffe⟩
def st458752 : State := ⟨0xdfcdf,0xdfcdf,0x6fd77,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st460800 : State := ⟨0xe0cdd,0xe0cdd,0x70576,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st462848 : State := ⟨0xe1cdd,0xe1cdd,0x70d75,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st464896 : State := ⟨0xe2cd9,0xe2cd9,0x71575,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st466944 : State := ⟨0xe3cd9,0xe3cd9,0x71d74,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st468992 : State := ⟨0xe4cd7,0xe4cd7,0x72572,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st471040 : State := ⟨0xe5cd5,0xe5cd5,0x72d71,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st473088 : State := ⟨0xe6cd3,0xe6cd3,0x7356f,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st475136 : State := ⟨0xe7cd1,0xe7cd1,0x73d6d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st477184 : State := ⟨0xe8cd1,0xe8cd1,0x7456d,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st479232 : State := ⟨0xe9ccd,0xe9ccd,0x74d6c,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st481280 : State := ⟨0xeaccd,0xeaccd,0x7556b,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st483328 : State := ⟨0xebccb,0xebccb,0x75d69,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st485376 : State := ⟨0xeccc9,0xeccc9,0x76567,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffe⟩
def st487424 : State := ⟨0xedcc7,0xedcc7,0x76d65,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st489472 : State := ⟨0xeecc5,0xeecc5,0x77563,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st491520 : State := ⟨0xefcc5,0xefcc5,0x77d61,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st493568 : State := ⟨0xf0cc1,0xf0cc1,0x7855f,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st495616 : State := ⟨0xf1cc1,0xf1cc1,0x78d5d,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st497664 : State := ⟨0xf2cbf,0xf2cbf,0x7955c,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st499712 : State := ⟨0xf3cbd,0xf3cbd,0x79d5b,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st501760 : State := ⟨0xf4cbb,0xf4cbb,0x7a55a,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st503808 : State := ⟨0xf5cb9,0xf5cb9,0x7ad57,0x2,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st505856 : State := ⟨0xf6cb9,0xf6cb9,0x7b556,0x2,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st507904 : State := ⟨0xf7cb7,0xf7cb7,0x7bd56,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st509952 : State := ⟨0xf8cb5,0xf8cb5,0x7c555,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st512000 : State := ⟨0xf9cb3,0xf9cb3,0x7cd54,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st514048 : State := ⟨0xfacb1,0xfacb1,0x7d552,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdfffffe⟩
def st516096 : State := ⟨0xfbcb1,0xfbcb1,0x7dd50,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st518144 : State := ⟨0xfccaf,0xfccaf,0x7e54f,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st520192 : State := ⟨0xfdcad,0xfdcad,0x7ed4d,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st522240 : State := ⟨0xfecab,0xfecab,0x7f54b,0x2,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st524288 : State := ⟨0xffca9,0xffca9,0x7fd4b,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st526336 : State := ⟨0x100ca9,0x100ca9,0x8054a,0x0,0x13b,0x9def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st528384 : State := ⟨0x101ca5,0x101ca5,0x80d49,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st530432 : State := ⟨0x102ca5,0x102ca5,0x81548,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st532480 : State := ⟨0x103ca3,0x103ca3,0x81d47,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st534528 : State := ⟨0x104ca1,0x104ca1,0x82546,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bffffffe⟩
def st536576 : State := ⟨0x105ca1,0x105ca1,0x82d44,0x0,0x13b,0x27bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st538624 : State := ⟨0x106c9d,0x106c9d,0x83543,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st540672 : State := ⟨0x107c9d,0x107c9d,0x83d42,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st542720 : State := ⟨0x108c9b,0x108c9b,0x84540,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st544768 : State := ⟨0x109c99,0x109c99,0x84d3f,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7fffffffe⟩
def st546816 : State := ⟨0x10ac99,0x10ac99,0x8553b,0x2,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st548864 : State := ⟨0x10bc95,0x10bc95,0x85d3b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st550912 : State := ⟨0x10cc95,0x10cc95,0x8653a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st552960 : State := ⟨0x10dc93,0x10dc93,0x86d39,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st555008 : State := ⟨0x10ec91,0x10ec91,0x87537,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st557056 : State := ⟨0x10fc91,0x10fc91,0x87d35,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st559104 : State := ⟨0x110c8d,0x110c8d,0x88533,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st561152 : State := ⟨0x111c8d,0x111c8d,0x88d31,0x0,0x13b,0xd7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st563200 : State := ⟨0x112c8b,0x112c8b,0x89530,0x0,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st565248 : State := ⟨0x113c89,0x113c89,0x89d2e,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st567296 : State := ⟨0x114c89,0x114c89,0x8a52d,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st569344 : State := ⟨0x115c85,0x115c85,0x8ad2b,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st571392 : State := ⟨0x116c85,0x116c85,0x8b52a,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st573440 : State := ⟨0x117c83,0x117c83,0x8bd29,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st575488 : State := ⟨0x118c81,0x118c81,0x8c529,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st577536 : State := ⟨0x119c81,0x119c81,0x8cd27,0x2,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdff7fffffffe⟩
def st579584 : State := ⟨0x11ac7f,0x11ac7f,0x8d527,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st581632 : State := ⟨0x11bc7d,0x11bc7d,0x8dd24,0x0,0x13b,0x3bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st583680 : State := ⟨0x11cc7b,0x11cc7b,0x8e523,0x0,0x13b,0x7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st585728 : State := ⟨0x11dc79,0x11dc79,0x8ed22,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st587776 : State := ⟨0x11ec79,0x11ec79,0x8f522,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st589824 : State := ⟨0x11fc77,0x11fc77,0x8fd20,0x0,0x13b,0x77bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st591872 : State := ⟨0x120c75,0x120c75,0x9051e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st593920 : State := ⟨0x121c75,0x121c75,0x90d1e,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st595968 : State := ⟨0x122c71,0x122c71,0x9151d,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bfff7fffffffe⟩
def st598016 : State := ⟨0x123c71,0x123c71,0x91d19,0x0,0x13b,0x5ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st600064 : State := ⟨0x124c6f,0x124c6f,0x92518,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st602112 : State := ⟨0x125c6d,0x125c6d,0x92d17,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st604160 : State := ⟨0x126c6d,0x126c6d,0x93516,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st606208 : State := ⟨0x127c6b,0x127c6b,0x93d15,0x0,0x13b,0xbdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st608256 : State := ⟨0x128c69,0x128c69,0x94514,0x0,0x13b,0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st610304 : State := ⟨0x129c67,0x129c67,0x94d11,0x0,0x13b,0x17bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st612352 : State := ⟨0x12ac65,0x12ac65,0x95510,0x0,0x13b,0x37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7ffff7fffffffe⟩
def st614400 : State := ⟨0x12bc65,0x12bc65,0x95d0c,0x2,0x13b,0xf7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st616448 : State := ⟨0x12cc63,0x12cc63,0x9650c,0x0,0x13b,0x2f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st618496 : State := ⟨0x12dc61,0x12dc61,0x96d0b,0x0,0x13b,0x6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st620544 : State := ⟨0x12ec61,0x12ec61,0x9750a,0x0,0x13b,0xef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st622592 : State := ⟨0x12fc5f,0x12fc5f,0x97d09,0x0,0x13b,0x1ef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st624640 : State := ⟨0x130c5d,0x130c5d,0x98507,0x0,0x13b,0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st626688 : State := ⟨0x131c5b,0x131c5b,0x98d06,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st628225 : State := ⟨0x13285b,0x55c,0x99307,0x0,0x13b,0x1def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
def st628226 : State := ⟨0x13285b,0x48,0x99307,0x0,0x13b,0x3def7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdeffffff7fffffffe⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h2048 : run 2048 st0 = some st2048 := checkedBothPairEvent (st:=1) (span:=2006) (lo:=1) (len:=2021) (m:=229) (pack:=0x23002900000050001200001a0000004700340026000004000000070008003d000700000a001e0027000042001c00000a00003e00080000190000003e004300001b00050004002500002a00060000001000003c00090000000000020000001100000029000003001a00001700000019002c00001e0012000300060000002800310000110003000032000008003b001b00001b0010000009001000000005000800000021000002002000000a00060000001e0008000500000f00000300050000000f00080017000003000f00000500010013000400000a000000000900000600000002000000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h4096 : run 2048 st2048 = some st4096 := checkedBothPairEvent (st:=2006) (span:=2030) (lo:=4041) (len:=2037) (m:=142) (pack:=0x1100000019000030001400000023003d00000034001100003400005400000e008d000018000e00150000000f000017000000080000001700002e003b00001f0000160000000f0000180006000000300000180048000100007a00001a007b000016004000004e002400001300000004000b00003e000f00000019000035001700000c005e000024000800000051) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h6144 : run 2048 st4096 = some st6144 := checkedBothPairEvent (st:=4035) (span:=2034) (lo:=8113) (len:=2041) (m:=145) (pack:=0xc001d000000240000180023000c004b0000000f00001f000057003c0000000100003700005900100000060000160000003000006b003300001900003c000000070000000007000029002500260000002100000c000000070000003d001a005000003c000000170025000023006a00000900010000001b00000000005800003e0024005200000c00000030004b00000600) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h8192 : run 2048 st6144 = some st8192 := checkedBothPairEvent (st:=6068) (span:=2040) (lo:=12193) (len:=2042) (m:=122) (pack:=0x16000030003900004400002e0000004a002f0000001d00000d00003d000034000023000100ba00000300002500000a00290000005800002c0005000036002d000012000000700000350005000000004700000a00007900000f0030000044000034000000003400560000004e000000000010000022001000002e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h10240 : run 2048 st8192 = some st10240 := checkedBothPairEvent (st:=8107) (span:=2039) (lo:=16275) (len:=2042) (m:=110) (pack:=0x26000000110000360000270000002f0000001d002c000008002c00ae000005009f0000002100004e0000a20000010000560000001000190000550000000900000073000018000000bd00001700002d000e00000100007c0021002d000002000016000008001e000000750000001e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h12288 : run 2048 st10240 = some st12288 := checkedBothPairEvent (st:=10145) (span:=2041) (lo:=20357) (len:=2043) (m:=82) (pack:=0x19001d00005d00003800620000001b0000003f00003900002b000000070030ff002e002000002e0000ab001700000c00001f00000f000000ce00470000850000210000002b0000030097000055000030002e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h14336 : run 2048 st12288 = some st14336 := checkedBothPairEvent (st:=12185) (span:=2039) (lo:=24441) (len:=2044) (m:=108) (pack:=0x4b00004e00002c0016000000110000002800001e000600001000001a006a0000070000008200001d00060000003d0000a6000058005d00001900006a00000f000000003d000c002d00000000002b00001600006e00005900190000001d0000120000490000a2004500000020) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h16384 : run 2048 st14336 = some st16384 := checkedBothPairEvent (st:=14223) (span:=2043) (lo:=28527) (len:=2044) (m:=100) (pack:=0x8100004500005400870000910000000700003e002b00000c00009a0000000900003b00003f00030000130000004600001a00450000005a000033000006004400030000bc001900003500380000630000020000130000610000002f000000060009000006) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h18432 : run 2048 st16384 = some st18432 := checkedBothPairEvent (st:=16265) (span:=2039) (lo:=32613) (len:=2045) (m:=100) (pack:=0x6d001c00004e000043002f000000170000130034000035002f00000300001a00000e000000510000c2002c0000000700007200000056000000002200003d00000008002100000600005a0000a400002800001a0046000022001200004f009c0003000045) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h20480 : run 2048 st18432 = some st20480 := checkedBothPairEvent (st:=18303) (span:=2043) (lo:=36701) (len:=2045) (m:=80) (pack:=0x4b000074002100000000003b0000220000250000006f00000f0000005e00020000001e000000ac0000100000a600270000000f0000850000c500510000100000df00003e000600000000008400810000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h22528 : run 2048 st20480 = some st22528 := checkedBothPairEvent (st:=20345) (span:=2040) (lo:=40789) (len:=2045) (m:=80) (pack:=0x4400006b009700450000008900000d00002a001a0000230000d800004500000030000c00190000100000008d00002e00001f00006b000020007e00002200000060005100003f00330000120019000070) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h24576 : run 2048 st22528 = some st24576 := checkedBothPairEvent (st:=22384) (span:=2042) (lo:=44877) (len:=2045) (m:=83) (pack:=0x3d0084000021000000cd00002300000600001200460000440000ab00001500000300005d00fa0000270000004d00000010000027003000006200001800001a0000850000500008005e0000190000006d00000c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h26624 : run 2048 st24576 = some st26624 := checkedBothPairEvent (st:=24425) (span:=2044) (lo:=48965) (len:=2045) (m:=92) (pack:=0x180000f1000024001b0000030000480000009c00008400003800120000500000390000002600003b000021000000070000003200000022000027000d00940000004c00007a0060003f00004f00005000000c00003b0000300000001d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h28672 : run 2048 st26624 = some st28672 := checkedBothPairEvent (st:=26468) (span:=2042) (lo:=53053) (len:=2045) (m:=78) (pack:=0x9004c00002400000060000000f800000b00800000150000f100004b003100600000000045000035000b0000260000360000540077000000080000410000009b0000000069000f0000001900006d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h30720 : run 2048 st28672 = some st30720 := checkedBothPairEvent (st:=28509) (span:=2044) (lo:=57141) (len:=2046) (m:=95) (pack:=0x5a000012000600001e00004c00001e00004900005b00002800006a000018003f00002b00000c000000410019000080000005006a00001a0069000000570000000e0000002700007900002b0000003b0038009f00008500002d00001700002d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h32768 : run 2048 st30720 = some st32768 := checkedBothPairEvent (st:=30552) (span:=2043) (lo:=61231) (len:=2046) (m:=103) (pack:=0x32004a000000120000004800001700190000de0000001000002b00005e00be00002d0000330000001500000000380000180000580000000b00ec0000000700003d0000005700000054000000000008003d00004200000400190000001700003e0000000600007c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h34816 : run 2048 st32768 = some st34816 := checkedBothPairEvent (st:=32594) (span:=2044) (lo:=65321) (len:=2045) (m:=90) (pack:=0x4900002d00090000600000000d00650000340000640000000400004e000000330000006000000007000073000000140000da000000320048000046000000260000009b00000700007c0025004600001300008100000058000032) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h36864 : run 2048 st34816 = some st36864 := checkedBothPairEvent (st:=34637) (span:=2044) (lo:=69409) (len:=2047) (m:=86) (pack:=0x170000000300ae0000690000970000001f000009000000000037004200003400002b0000005000008d0000850000080081000000100000530000ab0000007a00001800007a0000001600004700000000002200000078) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h38912 : run 2048 st36864 = some st38912 := checkedBothPairEvent (st:=36680) (span:=2045) (lo:=73501) (len:=2045) (m:=118) (pack:=0x700006000002300002b00000011002f0000003000004e00002a003f00003c0000002f00002200000d00004900000c0000000700000073000f0000005a00060000004e00002b0000450000000cff00000047000800005800001a0000002f0000001600008a000021000000490000160000001900000a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h40960 : run 2048 st38912 = some st40960 := checkedBothPairEvent (st:=38724) (span:=2044) (lo:=77589) (len:=2047) (m:=57) (pack:=0x200e000610000f10000e100420000da00000300b800001800001700000100000600000018005a00000045ff0020000019000045000009007e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h43008 : run 2048 st40960 = some st43008 := checkedBothPairEvent (st:=40767) (span:=2045) (lo:=81681) (len:=2045) (m:=95) (pack:=0x1400004100005e0000f1000074000000000f0000000700007b004f0000100000007200009d000033001e000035003400005b00000089000000070000010000340000006700001a000002005f0000000500004e00003d00001c00000f000032) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h45056 : run 2048 st43008 = some st45056 := checkedBothPairEvent (st:=42811) (span:=2043) (lo:=85769) (len:=2046) (m:=78) (pack:=0x5e000084000000210000006100007c00005800001900004c0000002e0000002100003500f200001900004c0000170000430000006000003300620000003d000022000000e7000072000000240028) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h47104 : run 2048 st45056 = some st47104 := checkedBothPairEvent (st:=44853) (span:=2045) (lo:=89859) (len:=2045) (m:=63) (pack:=0xa70000640000a70000070000000b00540000f100007700009d004600002800004f00002600001900005000008500007e00510000a70000600000000b000008) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h49152 : run 2048 st47104 = some st49152 := checkedBothPairEvent (st:=46897) (span:=2044) (lo:=93947) (len:=2046) (m:=95) (pack:=0x21006900004000005a00000f00000057000000fb002e00001500004b000000170000160000008d000085000046000047003300009800001a0000290000005800004f00004c0000000600002800002000000300380000000032000000110014) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h51200 : run 2048 st49152 = some st51200 := checkedBothPairEvent (st:=48940) (span:=2045) (lo:=98037) (len:=2047) (m:=79) (pack:=0x360000006100001b0029000000c40000f90000007b000011000a004f000057000000620000170000170000010000a30000840030002e00000000004d0000002200005200002f0000006b0000850000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h53248 : run 2048 st51200 = some st53248 := checkedBothPairEvent (st:=50984) (span:=2044) (lo:=102129) (len:=2046) (m:=119) (pack:=0xc0000060000001000004900003600002e0000000000000048000d00008400003c0000001800000b00cb0000002a0000030000770000150038000000070000b200000003005300001b0000a800002b00003e001e0000000000000800001e00000300002900001900004000001700005800006100000017) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h55296 : run 2048 st53248 = some st55296 := checkedBothPairEvent (st:=53027) (span:=2044) (lo:=106219) (len:=2046) (m:=81) (pack:=0x280000004f0000110000070000005700000083001c003d00000f0000006a000046000000330000980000450000005a00b500000300001a004e009000000061002a00000047002f00005e0000007200005e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h57344 : run 2048 st55296 = some st57344 := checkedBothPairEvent (st:=55070) (span:=2046) (lo:=110309) (len:=2047) (m:=95) (pack:=0x1900000007000000330000470017000000070000004600000e0000000073000009000f0000640000710000570000000700000057000000a70000000200003800000008000006001e0000280000f100008500006100007400190000150000f0) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h59392 : run 2048 st57344 = some st59392 := checkedBothPairEvent (st:=57115) (span:=2046) (lo:=114401) (len:=2047) (m:=88) (pack:=0xa00000058000028000000e1000030001e0000850000850000070000003c0000002100001d0000003500004a0000100000005c00310000ba000006000000070000006d0000390000001700008700003400002300b2000050) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h61440 : run 2048 st59392 = some st61440 := checkedBothPairEvent (st:=59160) (span:=2044) (lo:=118493) (len:=2046) (m:=86) (pack:=0x2000000003d0000070000003c00007d00000061000000040000000f003600005000001900008500570000001000003600008c0000002a00002d008d00310000f60000f1000008003f00000900001f0000000f00008c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h63488 : run 2048 st61440 = some st63488 := checkedBothPairEvent (st:=61203) (span:=2044) (lo:=122583) (len:=2047) (m:=72) (pack:=0x3400003b000036000085000012000f000000740000570000bd000095000000830000070000002d0000005e0000006000009300ba00006800000010001900000300009b0062000015) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h65536 : run 2048 st63488 = some st65536 := checkedBothPairEvent (st:=63246) (span:=2046) (lo:=126675) (len:=2046) (m:=82) (pack:=0x27000028000054000035006000001f0000850000f10000170000010000220000004d0000001000003000650000003e006a0000c20000130000180000c5009700000700006700000014000018000034000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h67584 : run 2048 st65536 = some st67584 := checkedBothPairEvent (st:=65291) (span:=2046) (lo:=130765) (len:=2047) (m:=69) (pack:=0x53001200004aff0000490000070000002f0000002d0000c7002a0000610000002100002300000046008500003c0000000000680000008500460000850000bb000034000034) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h69632 : run 2048 st67584 = some st69632 := checkedBothPairEvent (st:=67336) (span:=2046) (lo:=134857) (len:=2047) (m:=76) (pack:=0x450000f10000460000003c0000b90000001000140000090000000300000a00003800000000460000006fff00004800007300110008000e00000062000072000000750000009d000065000009) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h71680 : run 2048 st69632 = some st71680 := checkedBothPairEvent (st:=69381) (span:=2046) (lo:=138949) (len:=2047) (m:=80) (pack:=0xcf00002b00001a0000ad000c0000a00000004900001e0000970000d60000002f0000003000100000330000003300001a0000340000350000210000340000004600007c00000000050000bd001900003f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h73728 : run 2048 st71680 = some st73728 := checkedBothPairEvent (st:=71426) (span:=2045) (lo:=143041) (len:=2047) (m:=85) (pack:=0x5400002900005c00d500001900000600000000a7000000080000170000008500006b00003d006200001000000094000012000016ff0000000f000035004f000028000600001f00000f0000002f0000008900000033) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h75776 : run 2048 st73728 = some st75776 := checkedBothPairEvent (st:=73470) (span:=2047) (lo:=147133) (len:=2047) (m:=70) (pack:=0x690000baff00004400002d00003c008400000060000000230000a700000004004f0000020000005c000092005a00006a00001900002b00000058000012000071000028000007) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h77824 : run 2048 st75776 = some st77824 := checkedBothPairEvent (st:=75516) (span:=2042) (lo:=151225) (len:=2046) (m:=91) (pack:=0x4500002a00002d00000004000000610000005700000047001000008e00000700000058000027ff00000400002d0000003100530000240079000039000017000061000000c400170000006200005800003c001c00070000000a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h79872 : run 2048 st77824 = some st79872 := checkedBothPairEvent (st:=77557) (span:=2047) (lo:=155315) (len:=2046) (m:=79) (pack:=0x6500760000200000090000e600001000000800004e00001900003c000000b2000007000000020000070000410000007c000033000000f100007c000001000071000039003000005f0000000000cc00) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h81920 : run 2048 st79872 = some st81920 := checkedBothPairEvent (st:=79603) (span:=2045) (lo:=159405) (len:=2047) (m:=79) (pack:=0x550000d400000a00002b00004d00001b000019000033002aff00008000006f00001f000000480000190000010056000024000e0000002b0000310000000100004e00004400005c004f0000150000eb) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h83968 : run 2048 st81920 = some st83968 := checkedBothPairEvent (st:=81647) (span:=2043) (lo:=163497) (len:=2047) (m:=89) (pack:=0x35000019000047002100008d00000016000080000078004200005000006200003b0000240000000c002100000000001000001d0000003000600000002200003d0000000bff000000006d0000380000002400cd000007000030) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h86016 : run 2048 st83968 = some st86016 := checkedBothPairEvent (st:=83689) (span:=2044) (lo:=167589) (len:=2047) (m:=87) (pack:=0x1a00002d00001b003b000000006f006c000011000000000092001300000000000e000000b200004600000033000082ff00005900150000520000001000005000190000730000000000c000000030000027000007000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h88064 : run 2048 st86016 = some st88064 := checkedBothPairEvent (st:=85732) (span:=2045) (lo:=171681) (len:=2047) (m:=76) (pack:=0x69009600008500000100003400009300000000220000440000eb002b000022000000600000bb00003400005200001700000cff00000b00000c00000003006600002b00000058000015000009) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h90112 : run 2048 st88064 = some st90112 := checkedBothPairEvent (st:=87776) (span:=2047) (lo:=175773) (len:=2047) (m:=87) (pack:=0x8f0000330000570000005a0000580010000000720000ab0000004300005800000010001900000c0000d10000000e00000057001200001a00bb0000c40000090000570000070000002f0000002500000006000028000033) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h92160 : run 2048 st90112 = some st92160 := checkedBothPairEvent (st:=89822) (span:=2047) (lo:=179865) (len:=2047) (m:=91) (pack:=0x10000c3000000100000460000300000001d000000060000f100002800005b0000360019000060000000004300000061000034000000001700003f004500007b000000d50043000004000000930000000000002d00002f00000037) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h94208 : run 2048 st92160 = some st94208 := checkedBothPairEvent (st:=91868) (span:=2044) (lo:=183957) (len:=2047) (m:=98) (pack:=0x4c0000070000620000170000003d0000000300ae00004f0000610000000d000070000000c8000035002a0000001100000500000030000d00008400002100000062002000002d0000190000004d0000004500006100000000007b0000590010000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h96256 : run 2048 st94208 = some st96256 := checkedBothPairEvent (st:=93911) (span:=2046) (lo:=188049) (len:=2047) (m:=84) (pack:=0x6000000070000aa0000110000d500001a0000570000000f00001b0033000071ff007300000600002f000000300000610000002100002a00000008000022001000006000002800000c00000096000000600000a5) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h98304 : run 2048 st96256 = some st98304 := checkedBothPairEvent (st:=95956) (span:=2047) (lo:=192141) (len:=2047) (m:=99) (pack:=0x250000270000780000860000690000070000004e00002c006b00000e000000460000000f0000070000330000000700000007003400002a000000430000006b000000100000850000bc000014000039000016000000006b00002a00ab00005d00000015) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h100352 : run 2048 st98304 = some st100352 := checkedBothPairEvent (st:=98002) (span:=2046) (lo:=196233) (len:=2048) (m:=60) (pack:=0x3ff00340000002a0000f100006100000005000060ff00003300002400b100004700005800003900004a00006a00007200000a000000550000570008) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h102400 : run 2048 st100352 = some st102400 := checkedBothPairEvent (st:=100047) (span:=2046) (lo:=200327) (len:=2047) (m:=68) (pack:=0x1b00730000000f0000330000000000b9000066007eff00000300003000003300008500000a00003000003d0000230000006f00660000070000c400007c0000008f000037) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h104448 : run 2048 st102400 = some st104448 := checkedBothPairEvent (st:=102092) (span:=2046) (lo:=204419) (len:=2047) (m:=79) (pack:=0xbf00002b00003500004e00000f0000000000050000290000c6000063005b00000300007c00007a000000240000d60000190000c1001400003e002b00006b00000e0000000900001800002100000098) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h106496 : run 2048 st104448 = some st106496 := checkedBothPairEvent (st:=104137) (span:=2045) (lo:=208511) (len:=2047) (m:=79) (pack:=0x280000004600003d00003b0000b400003f00004c0000002bfe00002200003d003d0000009100000300003d006200005f00000000000e000000050000000000b50000e400090000000f000085000005) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h108544 : run 2048 st106496 = some st108544 := checkedBothPairEvent (st:=106181) (span:=2046) (lo:=212603) (len:=2047) (m:=79) (pack:=0xe200000005007c0000a00000220000002a0000360000170000200000002d000011000033000000a80000960002002c00000049000049000035001a000010000000210000f10000db00000000000053) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h110592 : run 2048 st108544 = some st110592 := checkedBothPairEvent (st:=108226) (span:=2046) (lo:=216695) (len:=2047) (m:=56) (pack:=0x38000060000000ff001f00007c00002100000023008e000010000013ff00007f00008b00c00000850000190000009300000000003d00007d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h112640 : run 2048 st110592 = some st112640 := checkedBothPairEvent (st:=110271) (span:=2046) (lo:=220787) (len:=2047) (m:=86) (pack:=0x320000610000001c00005500008500002d00005f0000001a00180000002b0004000000360000000f00007b000000640000200000000600003500004e0000a800001200003300001900005800001a00cd0000850000b9) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h114688 : run 2048 st112640 = some st114688 := checkedBothPairEvent (st:=112316) (span:=2047) (lo:=224879) (len:=2048) (m:=89) (pack:=0x2d00007e0000050000720000007c00003c000000ba00002d000000002f000000360000a5001d000000180000004300000036000085000006000000d90000000c000072006200000022000022000000a8001000000007000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h116736 : run 2048 st114688 = some st116736 := checkedBothPairEvent (st:=114362) (span:=2045) (lo:=228973) (len:=2047) (m:=87) (pack:=0x43000000f000003a0000370000290000c50000003000001400001a0049000006000e00000000630030000000470000110000de00008500005000000e000000b10000002e00000c000900007600003b0000000e00000019) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h118784 : run 2048 st116736 = some st118784 := checkedBothPairEvent (st:=116406) (span:=2046) (lo:=233065) (len:=2047) (m:=85) (pack:=0xf0000190000002b000018000000610000000600002800009400003100002b000000940000000000ed0000003b007800004c0000001b00004500006100000007000000c300003500005500000064004800002a0070) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h120832 : run 2048 st118784 = some st120832 := checkedBothPairEvent (st:=118451) (span:=2045) (lo:=237157) (len:=2048) (m:=65) (pack:=0x120000003f005300005600970000000000300000620000c20000970000004d0000000700003e00e50000410000000f0000770000b90000cb000007000000890006) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h122880 : run 2048 st120832 = some st122880 := checkedBothPairEvent (st:=120495) (span:=2047) (lo:=241251) (len:=2047) (m:=85) (pack:=0x1f0000006e0000000b003400004f0000a000000f0000007300002b000000a800001a00610000000000d30023000000070000004d0000002b0000f10000450000005800000d00005d00008400002b00000006000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h124928 : run 2048 st122880 = some st124928 := checkedBothPairEvent (st:=122541) (span:=2047) (lo:=245343) (len:=2047) (m:=65) (pack:=0xb2000024006f000000dd00003900007300000030000058ff00000f00000023000020007e0000170000010000230000480000001500007c000000720000d7000053) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h126976 : run 2048 st124928 = some st126976 := checkedBothPairEvent (st:=124587) (span:=2046) (lo:=249435) (len:=2047) (m:=80) (pack:=0x1700003100003b000000060000370039009c00008500009d0000520000a90000d10000001500003e002b00002500000030000097000085000035002e0000002f00000021000000004d0000004f000009) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h129024 : run 2048 st126976 = some st129024 := checkedBothPairEvent (st:=126632) (span:=2047) (lo:=253527) (len:=2048) (m:=87) (pack:=0x3b00003d0000100000100000007c004600008a00002c00004e00004b00003d000007000000e70000220000000c00004000000f0000005000000e0000003900ad00000007000000060000f100001000000022008600007a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h131072 : run 2048 st129024 = some st131072 := checkedBothPairEvent (st:=128678) (span:=2047) (lo:=257621) (len:=2046) (m:=80) (pack:=0x29000035000010000000100000001f00007e0000470000000700008500007b00000058000019000023000017000000c0ff0000002d003800006e00005000008400003b00002e00004f0000190000007f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h133120 : run 2048 st131072 = some st133120 := checkedBothPairEvent (st:=130724) (span:=2047) (lo:=261711) (len:=2048) (m:=61) (pack:=0x9b0000060000007b00300000050000f1003400001f0000d000004d00003600008d00000000005e0000002b000009002a0000f2000000a80000f100001b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h135168 : run 2048 st133120 = some st135168 := checkedBothPairEvent (st:=132770) (span:=2045) (lo:=265805) (len:=2047) (m:=74) (pack:=0xb800000050003300001100008500002200006200006900006d0000050000000029000008004600002c000033000000a800004800370000001600003b0000e10000b100006b0000440010) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h137216 : run 2048 st135168 = some st137216 := checkedBothPairEvent (st:=134814) (span:=2047) (lo:=269897) (len:=2047) (m:=88) (pack:=0x500000004d0000001100002f001500003400000000100000690000580000850000de00000010000004ff0000000700000003000060001e00000068000000450000005e000000470000007b0000000700008a00006500000b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h139264 : run 2048 st137216 = some st139264 := checkedBothPairEvent (st:=136860) (span:=2045) (lo:=273989) (len:=2048) (m:=83) (pack:=0x8a00001900000900b10000500000da0000001d0000004500005b00001e0000005b003b0000004500000e00000000006100060000000700004f000000f10000180000150000003700003100530000df00000007) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h141312 : run 2048 st139264 = some st141312 := checkedBothPairEvent (st:=138904) (span:=2049) (lo:=278083) (len:=2047) (m:=56) (pack:=0x6a000600000000000f00009700006f0000f50000f1000085000028000063006300007b0000004cff00003400003e0000380000000b000082) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h143360 : run 2048 st141312 = some st143360 := checkedBothPairEvent (st:=140952) (span:=2047) (lo:=282175) (len:=2048) (m:=64) (pack:=0x1500f000006a00001900000d00000036000000620000440000b2000058000007000000a7002400002a0000007b0000490000180000850000bb000034000010ff) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h145408 : run 2048 st143360 = some st145408 := checkedBothPairEvent (st:=142998) (span:=2046) (lo:=286269) (len:=2047) (m:=71) (pack:=0x5e0000850000f10000280000000000580000220000004600000000002e00003700007b00110000001000000800cd0000850000c40000002a00000f00009000007b000000590057) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h147456 : run 2048 st145408 = some st147456 := checkedBothPairEvent (st:=145043) (span:=2048) (lo:=290361) (len:=2047) (m:=76) (pack:=0x7a0000a4000017000000460000bb00003400002a000000570000007800790000190000b1000000c40000006900008e00002f0000002f00004f000034000042002e000000070000000c000007) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h149504 : run 2048 st147456 = some st149504 := checkedBothPairEvent (st:=147090) (span:=2046) (lo:=294453) (len:=2048) (m:=87) (pack:=0x380000190000002a0000004e00001b0000440000001700000000140000001e00002b008500008a000031000f000000060000de0000001fff0000a90000004500006b00001800001f00002e00003c0000001a00b2000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h151552 : run 2048 st149504 = some st151552 := checkedBothPairEvent (st:=149135) (span:=2046) (lo:=298547) (len:=2048) (m:=79) (pack:=0x18000036000000b8000019000022000000450000a600001c00000010000b00000c00008600009b00390000210000006100007c00740000600000470000240084000900004f00003400002b0000008b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h153600 : run 2048 st151552 = some st153600 := checkedBothPairEvent (st:=151180) (span:=2045) (lo:=302641) (len:=2047) (m:=75) (pack:=0x3400002d000010000000210000de00000051007b0000f100004400009900009800004600230000210000007d000049000003000006006300003c0000004500001b00006500002f00000040) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h155648 : run 2048 st153600 = some st155648 := checkedBothPairEvent (st:=153224) (span:=2046) (lo:=306733) (len:=2047) (m:=96) (pack:=0x1d000000070000a80000000d00003d003e000014000000620000300000c50000004600001a00001900a000003c0000003a000026000007000000570000006800000011002c00001b000030000000610000008d0000680000001a000046000046) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h157696 : run 2048 st155648 = some st157696 := checkedBothPairEvent (st:=155269) (span:=2047) (lo:=310825) (len:=2048) (m:=64) (pack:=0x58000008002e0000170000a70000006a0000110000b20000e700006200007200000078003300002f00000083ff00006a0000340000170000360000100000004b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h159744 : run 2048 st157696 = some st159744 := checkedBothPairEvent (st:=157315) (span:=2048) (lo:=314919) (len:=2048) (m:=81) (pack:=0x200004f00003c000000610000b20000000f0000050000090000680000bd0000350000ba00001200290000000100009400000dff00004d0000000a0000a20000002f0000003c0000002200009400000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h161792 : run 2048 st159744 = some st161792 := checkedBothPairEvent (st:=159362) (span:=2046) (lo:=319013) (len:=2047) (m:=81) (pack:=0x320000130000700000f10000070000004800002e000000750000001800000061003400001b00003300002d0000a8004aff0000620000002f0000001d000070000001000000008c00000006006200000005) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h163840 : run 2048 st161792 = some st163840 := checkedBothPairEvent (st:=161407) (span:=2045) (lo:=323105) (len:=2047) (m:=77) (pack:=0x2300004e0000760000330000f5000029003c000019000061000000060000440000ab000011000c00000c000000aa000000930000008e0000030000a80000000a001b000086001b00001700006e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h165888 : run 2048 st163840 = some st165888 := checkedBothPairEvent (st:=163451) (span:=2046) (lo:=327197) (len:=2048) (m:=99) (pack:=0x2700000e000000002200008500001a0000001d00002b007b00001f0000070000260000004100001900002b0000005800003e00600000340000f100008500001a004500000011002500001f00004b0000003700007b0000001100006000003c00000035) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h167936 : run 2048 st165888 = some st167936 := checkedBothPairEvent (st:=165496) (span:=2046) (lo:=331291) (len:=2048) (m:=66) (pack:=0x4700a00000002a0000100000007200008d0000005c00000300005f000000c60000d500003900190000670025000001ff000000f10000520000030000000700000030) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h169984 : run 2048 st167936 = some st169984 := checkedBothPairEvent (st:=167541) (span:=2047) (lo:=335385) (len:=2047) (m:=60) (pack:=0x10000d60000f100008500000600001200000f000000a700003600005a00200000005800005b0000af0000c600008c00240000440000a90000000048) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h172032 : run 2048 st169984 = some st172032 := checkedBothPairEvent (st:=169587) (span:=2048) (lo:=339477) (len:=2048) (m:=63) (pack:=0xef00006a0000190000f100003500480000002000001100002f0000ad0000de0000006200008700001f00001000003c00006b000000440000001900002100ce) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h174080 : run 2048 st172032 = some st174080 := checkedBothPairEvent (st:=171634) (span:=2046) (lo:=343571) (len:=2048) (m:=63) (pack:=0x480000c200004900001a0034000084000021000000ac00001100000c000016ff000000e700008600460000000600000f005a00003500008f0000cb00000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h176128 : run 2048 st174080 = some st176128 := checkedBothPairEvent (st:=173679) (span:=2046) (lo:=347665) (len:=2047) (m:=84) (pack:=0xc00002700220000002f000000680000003d000004001400006500008a0000c200003e0000002300007600000028000069000044000013002b0000060000002b00007b00000007000057000000970000f7000053) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h178176 : run 2048 st176128 = some st178176 := checkedBothPairEvent (st:=175724) (span:=2048) (lo:=351757) (len:=2047) (m:=52) (pack:=0x8700001dff00007c0000f100004600003000c20000003b00002000000000006800000057000000cf00004400006e000081000079) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h180224 : run 2048 st178176 = some st180224 := checkedBothPairEvent (st:=177771) (span:=2045) (lo:=355849) (len:=2048) (m:=66) (pack:=0x10000e00000b2000031000000480000240033000015000071ff005c0000c40000002a000036000018001900005000000e0000008e00003e000e000000c50000003f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h182272 : run 2048 st180224 = some st182272 := checkedBothPairEvent (st:=179815) (span:=2048) (lo:=359943) (len:=2048) (m:=76) (pack:=0x300000000000f00003600004d00002a0000000800a00000190000350000f60000d0000010000000de00008500000000180000210000003c006b00000008000054000000c8000000010000d8) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h184320 : run 2048 st182272 = some st184320 := checkedBothPairEvent (st:=181862) (span:=2049) (lo:=364037) (len:=2047) (m:=79) (pack:=0x7d000006000000720000000700003d0000003c00003f00003c0000000f00008500003400004f000049000016000000060000340000560000750000004e00002800000036000000150000c5ff0000da) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h186368 : run 2048 st184320 = some st186368 := checkedBothPairEvent (st:=183910) (span:=2046) (lo:=368129) (len:=2048) (m:=84) (pack:=0xa500000018ff00001000060000c50010000006000000005cff0000006200001700001a00006b008500003400004f0000100000002e000000000000005e0000004800003100000c002a0000450000002500000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h188416 : run 2048 st186368 = some st188416 := checkedBothPairEvent (st:=185955) (span:=2046) (lo:=372223) (len:=2048) (m:=75) (pack:=0x2b000000300000490000160000004d001400000067ff0000570000009700001900001900004f00003b0000b4000010000000610066000100007f0000060000007c0000a800000046000028) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h190464 : run 2048 st188416 = some st190464 := checkedBothPairEvent (st:=188000) (span:=2047) (lo:=376317) (len:=2047) (m:=92) (pack:=0xa00004600006a0000610000002100003f00006800000000000021000001000038000000840000220000100000e80000001100000c000025003100800000440000002f0000300000006400002000000001000052ff00000032000048) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h192512 : run 2048 st190464 = some st192512 := checkedBothPairEvent (st:=190046) (span:=2046) (lo:=380409) (len:=2048) (m:=74) (pack:=0xc0000c600004f000010000000de00001d000066000000580000009600001500008a00ad00000c00008500003b00000000b20000430000002f000000390000005100450000000f000033) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h194560 : run 2048 st192512 = some st194560 := checkedBothPairEvent (st:=192091) (span:=2045) (lo:=384503) (len:=2048) (m:=70) (pack:=0x9900004e007e000007000069000000190000fa00000032000000070000003c0000f10000840000001900001400000030006000000011006a0000100000080000f1000070004e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h196608 : run 2048 st194560 = some st196608 := checkedBothPairEvent (st:=194135) (span:=2047) (lo:=388597) (len:=2047) (m:=94) (pack:=0x1400008500001100004f00003400002b000000930000002d0000270000780000720000007c0000480021000022000000320000006200001700001a0000850000a0000005000000240000003d00000e000000460000001c0000004400008b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h198656 : run 2048 st196608 = some st198656 := checkedBothPairEvent (st:=196181) (span:=2047) (lo:=392689) (len:=2048) (m:=70) (pack:=0x7300003c000000b200008500004b00150000080000850000770000007500000007000000580000a90000f10000210000006100004900001500000000001c0000420097000043) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h200704 : run 2048 st198656 = some st200704 := checkedBothPairEvent (st:=198227) (span:=2047) (lo:=396783) (len:=2048) (m:=59) (pack:=0x5d002b00006e0000150000460000004d00000058000028ff000021000000190000970000f1000054006700920000010000240000007b0000000fff) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h202752 : run 2048 st200704 = some st202752 := checkedBothPairEvent (st:=200273) (span:=2048) (lo:=400877) (len:=2047) (m:=79) (pack:=0x320000a800000007000000330000070000f9000000090000700000001a0000ab003100007e000044000000002200000b00000c000007000000e700008d000000130000b00000003c0000730000005e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h204800 : run 2048 st202752 = some st204800 := checkedBothPairEvent (st:=202320) (span:=2046) (lo:=404969) (len:=2048) (m:=85) (pack:=0x7e0000570000002b00001a0035001a006100002f0000000300005c00000014000000190000f10000370000150000190000570000000700000072000085000062004e00000060004800006000000008000084000053) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h206848 : run 2048 st204800 = some st206848 := checkedBothPairEvent (st:=204365) (span:=2048) (lo:=409063) (len:=2048) (m:=74) (pack:=0x2800002b000000b00000110000850000b900001200000021000022ff000000a500000f000900007300003c000000230000170000008400000010000000070000f10000b400002300001f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h208896 : run 2048 st206848 = some st208896 := checkedBothPairEvent (st:=206412) (span:=2047) (lo:=413157) (len:=2046) (m:=80) (pack:=0x2100004900000093000000a100000f00007700001f000010006200004d000000850000e800000006000032ff00002b0000330000004d000011000000080000010000a40000002d00003300000c00004f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h210944 : run 2048 st208896 = some st210944 := checkedBothPairEvent (st:=208458) (span:=2046) (lo:=417247) (len:=2048) (m:=82) (pack:=0x1000042009300000c000077000002000016000035000092009300000f00000069000000100000006000008500009d00005200000c0020000000050000330000570000009700003400004f000010000000bd) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h212992 : run 2048 st210944 = some st212992 := checkedBothPairEvent (st:=210503) (span:=2047) (lo:=421341) (len:=2048) (m:=98) (pack:=0xb90000730000007b00002a00000058000057000000070000005800001700001a0000080060000000570000009700002a00000000004800000c00002f0000003c0000160000170000006b00002300004500001900003500000018007c000058000033) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h215040 : run 2048 st212992 = some st215040 := checkedBothPairEvent (st:=212549) (span:=2046) (lo:=425435) (len:=2047) (m:=73) (pack:=0xbe00000800003100750000610000006900002200007200000010000006000000e8000021000000ac00003a0000f2000036001c00006e00001100003400001900002600003900000091) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h217088 : run 2048 st215040 = some st217088 := checkedBothPairEvent (st:=214594) (span:=2049) (lo:=429527) (len:=2048) (m:=70) (pack:=0x4200001a0000340000df00001000000c0000770000d70000180000720000001800000047006a0000b1000000080000bb0000003200008500003c0000002e000000008000008f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h219136 : run 2048 st217088 = some st219136 := checkedBothPairEvent (st:=216642) (span:=2045) (lo:=433621) (len:=2048) (m:=78) (pack:=0xdf00002a00000000001500005e0000000400b10000850000520000170000840000600000000a000033009700000018000800003f000000430000f10000210048000033000000610000005700000d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h221184 : run 2048 st219136 = some st221184 := checkedBothPairEvent (st:=218686) (span:=2048) (lo:=437715) (len:=2048) (m:=58) (pack:=0x20000500000adff000000f100008500003600000f000000970010000058000000b20000c20000002b00008e000000600000450000003d000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h223232 : run 2048 st221184 = some st223232 := checkedBothPairEvent (st:=220733) (span:=2047) (lo:=441809) (len:=2048) (m:=68) (pack:=0x210000570000003d00003fff001e00001600000000006a00005000005f00000000001f00001a000001ffff0000520000420000003c0000001900008500001e004a000085) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h225280 : run 2048 st223232 = some st225280 := checkedBothPairEvent (st:=222779) (span:=2047) (lo:=445903) (len:=2047) (m:=72) (pack:=0x8000000ac00009e000d00000000005800001b0000006700006700001d00007b000000070000f10000690000000800e80000850000c400001a00002b00004d000036000034000001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h227328 : run 2048 st225280 = some st227328 := checkedBothPairEvent (st:=224825) (span:=2046) (lo:=449995) (len:=2048) (m:=73) (pack:=0x1e0000004800002a0004000000c60000610000005600000900001800190000360000ab000045000019000014000000520000d60000190000ec000012ff000007000000740057000022) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h229376 : run 2048 st227328 = some st229376 := checkedBothPairEvent (st:=226870) (span:=2047) (lo:=454089) (len:=2048) (m:=71) (pack:=0x3e0000340000b20000003c0000730000000100000c00001f0000000000900000003a000055001400007b0000003600003b00001b00000020007c0000d300002dff0000ba000042) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h231424 : run 2048 st229376 = some st231424 := checkedBothPairEvent (st:=228916) (span:=2047) (lo:=458183) (len:=2047) (m:=89) (pack:=0x89000044000009000034000000190000f100004800050000006100000030ff00001a00000f00002f0000001c000000100000003c0000000e0000001000003500006a00008a00001400004f00008500009f0000002f00000015) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h233472 : run 2048 st231424 = some st233472 := checkedBothPairEvent (st:=230962) (span:=2046) (lo:=462275) (len:=2048) (m:=84) (pack:=0x260000001d0000003c0000f100008c000000000063006800002a000000580000220000004600000083000072000000110000003c00220000003a00003600003500ea00002100002f00006e000043000000000020) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h235520 : run 2048 st233472 = some st235520 := checkedBothPairEvent (st:=233007) (span:=2046) (lo:=466369) (len:=2048) (m:=54) (pack:=0xa700000c00008500008100a9000000140000f100005500004a000010000000960000004500006b000093ff00003b00007a001e00001c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h237568 : run 2048 st235520 = some st237568 := checkedBothPairEvent (st:=235052) (span:=2048) (lo:=470463) (len:=2048) (m:=88) (pack:=0x5f00002a000000080000250000002600006a00003100000047000000490000002f000000310000560000002b0000030000070000004bff00005b0000160000000f00002300b200000f000000b8ff0000060000002b00003c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h239616 : run 2048 st237568 = some st239616 := checkedBothPairEvent (st:=237099) (span:=2046) (lo:=474557) (len:=2048) (m:=68) (pack:=0x33ff000065000070003c002d0000810000490000002200001900006a0000f10000030000001b000000610000e70000004b000000290000360000890000001a002a000026) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h241664 : run 2048 st239616 = some st241664 := checkedBothPairEvent (st:=239144) (span:=2048) (lo:=478651) (len:=2047) (m:=65) (pack:=0x390000570000740000002100003500006a0000f100005b000046ff00380000070000340000220000009600003300006c00002d000000c100005b00002e0000003f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h243712 : run 2048 st241664 = some st243712 := checkedBothPairEvent (st:=241191) (span:=2047) (lo:=482743) (len:=2048) (m:=54) (pack:=0x6a00001500008a0000f10000001800000700000041ff0000007c0000f10000850000e300000c0000fa0000002000160000002600004c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h245760 : run 2048 st243712 = some st245760 := checkedBothPairEvent (st:=243237) (span:=2048) (lo:=486837) (len:=2048) (m:=46) (pack:=0x140000f1000004ff000000f90000c40000002a000005000000000600007f00e8000044000000b0ff000007000087) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h247808 : run 2048 st245760 = some st247808 := checkedBothPairEvent (st:=245284) (span:=2044) (lo:=490931) (len:=2048) (m:=82) (pack:=0x9600005f0000002300003e003900420000190000450000002200003d0000001700001700004400001d0000170000000000001900006f00820000c600002800006b006a0000e4007800000700003d00000028) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h249856 : run 2048 st247808 = some st249856 := checkedBothPairEvent (st:=247327) (span:=2048) (lo:=495025) (len:=2048) (m:=73) (pack:=0x4000003600000c0000090000a00000340000360000005e000000b10000007b0000e0005efe0000002f0000000300002b003400008c0000910000001e00000f00000040000058000000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h251904 : run 2048 st249856 = some st251904 := checkedBothPairEvent (st:=249374) (span:=2047) (lo:=499119) (len:=2047) (m:=88) (pack:=0x550000b1000c00008a0000480000003a00000000002a00006e00000b000000730000610000002100000f000000900000004c00002a00000019000061000000270000bf00002800000c003300006b00008000000000000045) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h253952 : run 2048 st251904 = some st253952 := checkedBothPairEvent (st:=251420) (span:=2048) (lo:=503211) (len:=2048) (m:=89) (pack:=0x30000160000f200100000005700000700000000440000a00000420000170000160000000f000034000050006a00005800006200005600000000e70000070000000f0000610000004e00002200001f0000003000003100009c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h256000 : run 2048 st253952 = some st256000 := checkedBothPairEvent (st:=253467) (span:=2047) (lo:=507305) (len:=2048) (m:=72) (pack:=0x3000002400450000190000450000004e00003e000034000000004e00008d00006100006b0000340000c20000240000000600004bff001200007a00000008000040000000ae000086) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h258048 : run 2048 st256000 = some st258048 := checkedBothPairEvent (st:=255513) (span:=2048) (lo:=511399) (len:=2048) (m:=70) (pack:=0x12ff0000004000004f0000a000000b00004500000b000000120000000f00002b0000000e00000018000097000000d6ff0000280000190000d600001900006a0000240000009a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h260096 : run 2048 st258048 = some st260096 := checkedBothPairEvent (st:=257560) (span:=2048) (lo:=515493) (len:=2048) (m:=62) (pack:=0x770000f10000850000f100003000000038ff00009300001a00001d009c00000100000e0000000600008500006000001a000000720000670000130000002c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h262144 : run 2048 st260096 = some st262144 := checkedBothPairEvent (st:=259607) (span:=2045) (lo:=519587) (len:=2048) (m:=97) (pack:=0x1a0000720000390000000000000f00001b0000002f0000080000002b00002b0000470032000011000000a00000730000007b00002300110019000083000000d10000003a00001900000a0000002f00000097000085000066002f00000038000013) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h264192 : run 2048 st262144 = some st264192 := checkedBothPairEvent (st:=261651) (span:=2049) (lo:=523681) (len:=2048) (m:=86) (pack:=0x4800000061000000170000980000008400008600001900004e00005b00002800006a0000610000002100003c00000000005f0000f100000700000057000000060000630000008b00005200001700001800001e00000f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h266240 : run 2048 st264192 = some st266240 := checkedBothPairEvent (st:=263699) (span:=2046) (lo:=527775) (len:=2047) (m:=86) (pack:=0x9d00003500340000340000610000004900000c00000600000000000000940000de0000001000001900001600005200008f0000600000850000de0000100000001900000b000054000000070000360000080095000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h268288 : run 2048 st266240 = some st268288 := checkedBothPairEvent (st:=265744) (span:=2047) (lo:=531867) (len:=2048) (m:=80) (pack:=0x470000190000510000009c0000001a0000850000f10000330036000022000000940000010006000000100000450000005cff0000002f000028000005000000002d000018000069000034000085000054) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h270336 : run 2048 st268288 = some st270336 := checkedBothPairEvent (st:=267790) (span:=2047) (lo:=535961) (len:=2048) (m:=44) (pack:=0x930000850000f10000a90000004eff000038000024ff002100002d0000a800850000c200002d00001a000007) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h272384 : run 2048 st270336 = some st272384 := checkedBothPairEvent (st:=269836) (span:=2048) (lo:=540055) (len:=2048) (m:=47) (pack:=0xa0000160000190000f10000b700a50000170000880000f1000072000000100000f1000027ff000000d60000080055) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h274432 : run 2048 st272384 = some st274432 := checkedBothPairEvent (st:=271883) (span:=2048) (lo:=544149) (len:=2048) (m:=54) (pack:=0x530000de0000480000d50000f100001d0000003b00002800005400150000820000006c0000c40000b40000180000a800000046000048) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h276480 : run 2048 st274432 = some st276480 := checkedBothPairEvent (st:=273930) (span:=2046) (lo:=548243) (len:=2048) (m:=83) (pack:=0x3300001a000019002400b100003400006a00007700000c0000850000170000000000a70000002b00009b00000400004600007a00002d0000210000008c00000008000023004600003400008500009700000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h278528 : run 2048 st276480 = some st278528 := checkedBothPairEvent (st:=275975) (span:=2048) (lo:=552337) (len:=2048) (m:=82) (pack:=0x1a00002d00008500003500003c0000000f00005000190000350000c200630000850000070000004e0000720000002200001900005f0000000000da0000a40000e70000000700003100002500000010000001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h280576 : run 2048 st278528 = some st280576 := checkedBothPairEvent (st:=278022) (span:=2049) (lo:=556431) (len:=2047) (m:=81) (pack:=0x4800004400001f000086000044000000c500006b000000170000f10000d400000037000018000f0000002f00005b0000360000310000004c0000130000002d0000a00000002a00002b0000004d0000002a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h282624 : run 2048 st280576 = some st282624 := checkedBothPairEvent (st:=280070) (span:=2046) (lo:=560523) (len:=2049) (m:=73) (pack:=0x240000850000160000006e00d500006000002f0000005d00001900001a00004e0000f10000180000003000002d00000000005cff0000000800001800003d00000018003d00ab000042) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h284672 : run 2048 st282624 = some st284672 := checkedBothPairEvent (st:=282115) (span:=2047) (lo:=564619) (len:=2047) (m:=82) (pack:=0xb000000a400000b000000de0000350000002b00190000460000003c000076000033003c000000000600008e00000027ff0000003300001000005000000e0000008e0000850000340000610000003a000013) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h286720 : run 2048 st284672 = some st286720 := checkedBothPairEvent (st:=284161) (span:=2046) (lo:=568711) (len:=2048) (m:=70) (pack:=0x45000000580000d800003b000000430001000019000000f10000b40000e700001000340000120000006300010000008f000000004d0000a80000004600001900000069000031) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h288768 : run 2048 st286720 = some st288768 := checkedBothPairEvent (st:=286206) (span:=2046) (lo:=572805) (len:=2048) (m:=80) (pack:=0x9d006600000a0000004500000600000035005a00003b000022000000c20000003d0000220000008c000000180000000700006d000000020000870000003900005b0000c30000002b000085000042007a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h290816 : run 2048 st288768 = some st290816 := checkedBothPairEvent (st:=288251) (span:=2048) (lo:=576899) (len:=2048) (m:=74) (pack:=0xf0000280000ad0000cc0000004d000000070000340000610000004600007d0000003100000000c30000000f00000dff0000a100004e0000610000002b00006000007c00000006000005) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h292864 : run 2048 st290816 = some st292864 := checkedBothPairEvent (st:=290298) (span:=2048) (lo:=580993) (len:=2048) (m:=88) (pack:=0x1c00000015ff0000770000007700001900006a0000860038000000250000000800005cff000000610000000e0000002b00000f00110000004f00007d00002b0000580000070000001800000014000000400000005700000a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h294912 : run 2048 st292864 = some st294912 := checkedBothPairEvent (st:=292345) (span:=2047) (lo:=585087) (len:=2048) (m:=80) (pack:=0x29000000e70000a800120000a000001700003600001000000079ff00040000410000002a000036000043000000610000000f00003d0000460000190000000e000000a00000002100003500004e000045) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h296960 : run 2048 st294912 = some st296960 := checkedBothPairEvent (st:=294391) (span:=2048) (lo:=589181) (len:=2048) (m:=82) (pack:=0x62000000a90000f100002100000061000061000000008c00003f000d00000000001800005b0000002c0000300000003200008500002b0000005700003b00002d00006000000000960000001c000079000014) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h299008 : run 2048 st296960 = some st299008 := checkedBothPairEvent (st:=296438) (span:=2045) (lo:=593275) (len:=2047) (m:=75) (pack:=0x200000057000000070000460000770000002f0000001900008500005200c20000460000de000000100000110023000000b900005900000a000f002000003f00006a0000850000bd000032) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h301056 : run 2048 st299008 = some st301056 := checkedBothPairEvent (st:=298482) (span:=2046) (lo:=597367) (len:=2049) (m:=73) (pack:=0x470000100000de00001a00004a00660000002100008500005200009d0000220000002b00190000190000d600007c00000006000045000000a90000bb00005700000015003000001f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h303104 : run 2048 st301056 = some st303104 := checkedBothPairEvent (st:=300527) (span:=2049) (lo:=601463) (len:=2047) (m:=58) (pack:=0x410000f1000019000000840000006a00006c000017000031000092009700008500005700000097000027ff000000620000070000580000006900) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h305152 : run 2048 st303104 = some st305152 := checkedBothPairEvent (st:=302575) (span:=2048) (lo:=605555) (len:=2049) (m:=87) (pack:=0x4400000f0000001b0000580000002a0000f10000a00000004e00000f0000002e0000001e0000000e000000970000030000ec0000220000005f00000012006a0000170000002f000000920000bb0000340000060000003b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h307200 : run 2048 st305152 = some st307200 := checkedBothPairEvent (st:=304622) (span:=2046) (lo:=609651) (len:=2047) (m:=75) (pack:=0x370000110000830000005800001a007c0000006700000000460000006e0000c0000000f900006a00008500006b00000f0000070000f100004e001b00000c00002f00000018000b00000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h309248 : run 2048 st307200 = some st309248 := checkedBothPairEvent (st:=306667) (span:=2046) (lo:=613743) (len:=2048) (m:=73) (pack:=0x8300003400002900004000003b0000b400000cff003000001f0000850000500030000000930000004300001900003400003a0000000000220000003c00008500006600930000000028) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h311296 : run 2048 st309248 = some st311296 := checkedBothPairEvent (st:=308712) (span:=2047) (lo:=617837) (len:=2048) (m:=62) (pack:=0x4800006500004a0000003d000031ff0000004d0000007400a90000004f00001c0000006600004800de0000010000310000f1000085000035000033000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h313344 : run 2048 st311296 = some st313344 := checkedBothPairEvent (st:=310758) (span:=2046) (lo:=621931) (len:=2048) (m:=87) (pack:=0x49000060002000000028000000060000bb00000e0000250000d00000b400000b0000006900003b00002d00001a000068000000280000005a0000030000650000610000002100003f00002600000b006a0000007b00003d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h315392 : run 2048 st313344 = some st315392 := checkedBothPairEvent (st:=312803) (span:=2048) (lo:=626025) (len:=2048) (m:=82) (pack:=0x3e000006000000890000005c0000850000c0003f00005b0000340000190000140000002d00000000005700008500002b000000cc0000001000003600004d00001f0000d00000220000008100002100000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h317440 : run 2048 st315392 = some st317440 := checkedBothPairEvent (st:=314850) (span:=2046) (lo:=630119) (len:=2048) (m:=99) (pack:=0x2003f00000062000030000011000000070000120000003a00000f00004700004600001a000069000003000000240000e100001500004900002300003500080084000000970000d70000180000290000003000002700006b0000300000520000280003) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h319488 : run 2048 st317440 = some st319488 := checkedBothPairEvent (st:=316895) (span:=2047) (lo:=634213) (len:=2048) (m:=57) (pack:=0x4f000021000000cd000016ff000000e70000220000008c0000003d00008500000000c400003200001100003f0089007800008500004f000016) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h321536 : run 2048 st319488 = some st321536 := checkedBothPairEvent (st:=318941) (span:=2048) (lo:=638307) (len:=2048) (m:=73) (pack:=0x1c00000046000001ff00000000002300d60000c3000000250000000500000000002f0000006a00001900005800003b0000003d0000008500003d000000b1000077000094000056002f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h323584 : run 2048 st321536 = some st323584 := checkedBothPairEvent (st:=320988) (span:=2047) (lo:=642401) (len:=2048) (m:=67) (pack:=0x9d000000160000d000000d0000009100004e0000460000003c00004500cb0000004900003b0000b400004d00003600005a0000b100006a0000001800001900000070) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h325632 : run 2048 st323584 = some st325632 := checkedBothPairEvent (st:=323034) (span:=2048) (lo:=646495) (len:=2048) (m:=75) (pack:=0x400000260000002d00000000004000000062ff00000f000000df00008600390000270000008d0000220000002c0017000000f10000360000300000001a00003400000f000000a900007500) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h327680 : run 2048 st325632 = some st327680 := checkedBothPairEvent (st:=325081) (span:=2047) (lo:=650589) (len:=2048) (m:=71) (pack:=0x500005d00b00000170000340000f100000a0000004300000032000073000000300000250000002100008e000000b200000f0000a90000e0001c00000500000072000028000087) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h329728 : run 2048 st327680 = some st329728 := checkedBothPairEvent (st:=327127) (span:=2047) (lo:=654683) (len:=2048) (m:=73) (pack:=0x360000500057000000c40000000064002e00004900000e00000058000007000000a800003d000061000000320000090000a00000004f0000a800004900001600008d00000061000080) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h331776 : run 2048 st329728 = some st331776 := checkedBothPairEvent (st:=329173) (span:=2048) (lo:=658777) (len:=2048) (m:=81) (pack:=0x6700000f000000580000070000002c000093ff00003300003b000020000000007f002d0000a60000007d00003300006a000006000000620000390000480000007b00000007000028000089000008000018) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h333824 : run 2048 st331776 = some st333824 := checkedBothPairEvent (st:=331220) (span:=2045) (lo:=662871) (len:=2048) (m:=83) (pack:=0x75000000070000003000005700000094002e0000004e0000000000a800190000850000f100008900001500000051003000003c000000220000006c00000800004e0000610000003c00008500001900000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h335872 : run 2048 st333824 = some st335872 := checkedBothPairEvent (st:=333264) (span:=2048) (lo:=666965) (len:=2048) (m:=87) (pack:=0x940073000000490000150000f10000850000790000006200001100004f000061000000cc0000002f000000490000730000006200001700001600000011001b000000320000005c00000300000a00000c00000000003300) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h337920 : run 2048 st335872 = some st337920 := checkedBothPairEvent (st:=335311) (span:=2048) (lo:=671059) (len:=2047) (m:=112) (pack:=0xa00003200004e0000190000a100003300001900006a0000060000001800150000bf00000000004d0000000f0000004500000018000000290000630000150000490000002200000b0000002600002b00000000000900000030000068000000850000c300000005000000000021000094) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h339968 : run 2048 st337920 = some st339968 := checkedBothPairEvent (st:=337358) (span:=2048) (lo:=675151) (len:=2049) (m:=74) (pack:=0x9b000000060000850000f10000d700009400001700001600320000001000006b0000710000110000a0000000330000070000001eff00002b0000004d0000001a00001300000041000013) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h342016 : run 2048 st339968 = some st342016 := checkedBothPairEvent (st:=339405) (span:=2048) (lo:=679247) (len:=2047) (m:=86) (pack:=0x440000080000f100003500340000190000005f0000006000000010000084000000b8000000360000360000050000007d00000d00000062003b00002600000e0000004bff0000003000002f0000002f0000000a00004d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h344064 : run 2048 st342016 = some st344064 := checkedBothPairEvent (st:=341452) (span:=2047) (lo:=683339) (len:=2049) (m:=71) (pack:=0x6000030000fa000000300000d000006a0000100000003d00003300006a0000190000f1000010000000c30000fa0000000e0000001900000300a30000230000000700003f000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h346112 : run 2048 st344064 = some st346112 := checkedBothPairEvent (st:=343498) (span:=2047) (lo:=687435) (len:=2047) (m:=80) (pack:=0x490000190000160000004800005200005200007100100000610000002100003f00002f000000120000b200003d000022000000a80000ec0000770000007f000000dc0000110000170000003d000006) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h348160 : run 2048 st346112 = some st348160 := checkedBothPairEvent (st:=345544) (span:=2050) (lo:=691527) (len:=2049) (m:=84) (pack:=0xab0000c70000160000000f000006000000006100190000c400002b00003500001100450000003a00006b000000580000610000000600006a00001d00006600008500003d0000002f0000007f00000f0000006500) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h350208 : run 2048 st348160 = some st350208 := checkedBothPairEvent (st:=347593) (span:=2048) (lo:=695623) (len:=2047) (m:=79) (pack:=0x14000000590000500000720000000f0000f1000046000000170000e8000000b20000070000009500300000000300002a000000820000e300005e00005b0000190000140000002f000000250000000b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h352256 : run 2048 st350208 = some st352256 := checkedBothPairEvent (st:=349640) (span:=2047) (lo:=699715) (len:=2049) (m:=68) (pack:=0x100000007300005100007b002200005800002b00006e00001500006a0000e8000000630000af0000600000008e00006b0006000000a0000000b200100000003200000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h354304 : run 2048 st352256 = some st354304 := checkedBothPairEvent (st:=351686) (span:=2046) (lo:=703811) (len:=2047) (m:=65) (pack:=0x5200000000000800007100006300df0000ba0000f100008500004800009d000000070000190000005d0000009200001500009a0000003c00002b00580015000020) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h356352 : run 2048 st354304 = some st356352 := checkedBothPairEvent (st:=353731) (span:=2047) (lo:=707903) (len:=2049) (m:=72) (pack:=0xa70000000e00002d00000dff0000aa002200000006000055ff000061000000450000100000009d0000003e00002b0000005800008c0000003700002800000f0000005700000056) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h358400 : run 2048 st356352 = some st358400 := checkedBothPairEvent (st:=355777) (span:=2049) (lo:=711999) (len:=2047) (m:=79) (pack:=0x37000000000700009f000023005b0000008a0000070000005dff0000620000170000160000000100001500a500003400003400004f0000100000001d0000db00008500007b00000072000000070000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h360448 : run 2048 st358400 = some st360448 := checkedBothPairEvent (st:=357825) (span:=2048) (lo:=716091) (len:=2049) (m:=47) (pack:=0x3c0000f100008500001000007300006a0000600000d6000000c40000c0000f00000500d1ff0000002c00004f00002a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h362496 : run 2048 st360448 = some st362496 := checkedBothPairEvent (st:=359872) (span:=2047) (lo:=720187) (len:=2048) (m:=52) (pack:=0x27002a00006a0000070000000f0000f10000b0ff00004e00003a00002900008a0000840000001e0000e3000000070000740034ff) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h364544 : run 2048 st362496 = some st364544 := checkedBothPairEvent (st:=361918) (span:=2048) (lo:=724281) (len:=2048) (m:=67) (pack:=0x1700007b0000005f00000000000f000069000007002400000018000000e6000000460000f100001900006a0000720000007c0000340000b400000013ff00009a000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h366592 : run 2048 st364544 = some st366592 := checkedBothPairEvent (st:=363965) (span:=2049) (lo:=728375) (len:=2048) (m:=66) (pack:=0x120000040000000000b900003cff00000c0000ae00340000850000f100002800000000000800006000000800003400004b0000006d0000ba0000002f0000db00001d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h368640 : run 2048 st366592 = some st368640 := checkedBothPairEvent (st:=366013) (span:=2047) (lo:=732469) (len:=2048) (m:=69) (pack:=0x700000004d0000000700003600005200004400005600008c0000004600001a006200005700007b00e10000070000007b0000170000d800005000006200007100000900004e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h370688 : run 2048 st368640 = some st370688 := checkedBothPairEvent (st:=368059) (span:=2048) (lo:=736563) (len:=2048) (m:=81) (pack:=0x92ff00002e0000002500000002000096000000580000640000001e00001000002f0000009100001a00005500004a000034000036002a00008e0000340000bb000033000000600000001800000007000027) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h372736 : run 2048 st370688 = some st372736 := checkedBothPairEvent (st:=370106) (span:=2047) (lo:=740657) (len:=2048) (m:=77) (pack:=0xa50000d5ff0000002800002a0000003d00006100000021000085000003000016000000c00000110000200000000000690000f100001a002f000015000019002100004900006a00000600000008) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h374784 : run 2048 st372736 = some st374784 := checkedBothPairEvent (st:=372152) (span:=2046) (lo:=744751) (len:=2048) (m:=82) (pack:=0x70000007b0000ae0027000066ff0000000b00002f00000058000036000000990000c000008a0000001b0000001100000032000085000021000000070000006b0000000500004e0000070000008600020009) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h376832 : run 2048 st374784 = some st376832 := checkedBothPairEvent (st:=374197) (span:=2049) (lo:=748845) (len:=2048) (m:=77) (pack:=0x190000030000170000004600003400003300000083ff001000000c0000270000a7000000100000450000003d0000f10000220000005f00000007000057000000460000008a0000c300008a0000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h378880 : run 2048 st376832 = some st378880 := checkedBothPairEvent (st:=376245) (span:=2046) (lo:=752939) (len:=2048) (m:=66) (pack:=0x600000f100001000002300004e00006500008a0000720000005600000c00c2000000070000003b00001a0000f1000085000078007800000069000035000700000016) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h380928 : run 2048 st378880 = some st380928 := checkedBothPairEvent (st:=378290) (span:=2045) (lo:=757033) (len:=2048) (m:=85) (pack:=0xab0000180000005f00000000005e00000020ff0000bc001900006100007300003c0000003c00090000210000006100008b00000000001000004a00001500000000000500003c001b0000004d000000570000007f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h382976 : run 2048 st380928 = some st382976 := checkedBothPairEvent (st:=380334) (span:=2050) (lo:=761127) (len:=2048) (m:=93) (pack:=0x3b00006e00008100002a000000230000330000f1000040000000040000005700003400001800000046000000570000b2000000990000160000006100180000000000170000c400002b0000350000240000280000190000070000001f00) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h385024 : run 2048 st382976 = some st385024 := checkedBothPairEvent (st:=382383) (span:=2047) (lo:=765221) (len:=2048) (m:=65) (pack:=0x9000000500032000000460000f1000007000047000027ff000085000045000000a900008500000e00000a0000f10000070000003c0000001700002300005700ca) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h387072 : run 2048 st385024 = some st387072 := checkedBothPairEvent (st:=384429) (span:=2048) (lo:=769315) (len:=2048) (m:=88) (pack:=0x160000f10000160000005b000700000f000000000087000000280000330000340000610000005b0000300000070000005700000058000f000000070000a80000003d0000070000580000002a0000f100009e000000000069) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h389120 : run 2048 st387072 = some st389120 := checkedBothPairEvent (st:=386476) (span:=2048) (lo:=773409) (len:=2048) (m:=99) (pack:=0x2c00003c000000180000002b00006a0000610000002100008500000300006a006600005000003300008500001100001500000000003d000007000011000007000062000017000000ab000000430000120000003a0000610000002f000000d900000026) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h391168 : run 2048 st389120 = some st391168 := checkedBothPairEvent (st:=388523) (span:=2047) (lo:=777503) (len:=2048) (m:=73) (pack:=0x8100000014000000250000000e0000001000005c00000000003f00000010000000de000064005d00000079000300007c00000006000010000000de00009300002f00000039ff0000c5) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h393216 : run 2048 st391168 = some st393216 := checkedBothPairEvent (st:=390569) (span:=2048) (lo:=781597) (len:=2048) (m:=91) (pack:=0x6000000070000007b00000c00007700003200000035000045000000a40000360000d9000007000007000000080000004d000060000000007c002b00001f00005f0000006e0000b20000006800000058000060000021000000000d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h395264 : run 2048 st393216 = some st395264 := checkedBothPairEvent (st:=392616) (span:=2048) (lo:=785691) (len:=2048) (m:=71) (pack:=0x490000000300003a00340000850000190000d6000007000073000000cc000000320000007c000012000000040000d600001a00006900002d0046000017000000cd0000ab00003d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h397312 : run 2048 st395264 = some st397312 := checkedBothPairEvent (st:=394663) (span:=2047) (lo:=789785) (len:=2048) (m:=115) (pack:=0x6900003500002f000000250000006000001e004b00002b000046000000180000002f00000015000017000000009f00000c0000ad00003400002b00000057000097000000360000001f00000f000007000000570000004d00000060002c0000000700000f000000150000002e0000002a00004d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h399360 : run 2048 st397312 = some st399360 := checkedBothPairEvent (st:=396709) (span:=2047) (lo:=793879) (len:=2049) (m:=50) (pack:=0xc60000003d001b00003b0000b400008a000004ff00006e0000f10000060000007b000000f1000061000000960000007c0001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h401408 : run 2048 st399360 = some st401408 := checkedBothPairEvent (st:=398755) (span:=2048) (lo:=797975) (len:=2047) (m:=75) (pack:=0x440000a600004900005100004e0000060000002400cc0000005f000000100000004e00002c00005f000000850000a80000004600009300000b000000330000bf000027000000040000008e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h403456 : run 2048 st401408 = some st403456 := checkedBothPairEvent (st:=400802) (span:=2047) (lo:=802067) (len:=2049) (m:=66) (pack:=0x5c0000ba00006e00003000004f00001000000072000074007d004f0000f0000000280000b50000003c00000018000000370000140000007300009700000057000041) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h405504 : run 2048 st403456 = some st405504 := checkedBothPairEvent (st:=402848) (span:=2047) (lo:=806163) (len:=2047) (m:=76) (pack:=0x3a0000030000190000190000002f000014000049000000610000006100008d0000006100006900001a0000b70012000000000023004f0000f200001c00007600000a0000f10000a000000044) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h407552 : run 2048 st405504 = some st407552 := checkedBothPairEvent (st:=404894) (span:=2048) (lo:=810255) (len:=2049) (m:=77) (pack:=0xb000000e50000bb00003400007c0000070000150000002d0000000000a70000730000004d0000002f00001600000e000000390000003c004b0000f10000b10000003d0000610000002100004b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h409600 : run 2048 st407552 = some st409600 := checkedBothPairEvent (st:=406941) (span:=2048) (lo:=814351) (len:=2048) (m:=71) (pack:=0x1600002200000045000085000079000000090000070000e80000bb000043ff0000520000a700000700000058000007000f0000002a000000b100000010000035000018000000ba) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h411648 : run 2048 st409600 = some st411648 := checkedBothPairEvent (st:=408988) (span:=2047) (lo:=818445) (len:=2048) (m:=77) (pack:=0x5000007b0000001900008e000000180000002a00007b000000070000450000aa000019000000af0000ac003400003400008d000060000000009300003100370000550000005400001200000027) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h413696 : run 2048 st411648 = some st413696 := checkedBothPairEvent (st:=411034) (span:=2048) (lo:=822539) (len:=2048) (m:=64) (pack:=0x1800000094001a0000180000840000000c0000ad00003400002b0000002f000000c1000071000067ff000097000012005200008a000084000000500000050037) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h415744 : run 2048 st413696 = some st415744 := checkedBothPairEvent (st:=413081) (span:=2046) (lo:=826633) (len:=2048) (m:=83) (pack:=0x3d000056000000070000003400b20008005a0000360000620000002f00000022000085000010000000dd000000210000005600000000b10000002700003900003c000000d60000007c0015000000005100000d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h417792 : run 2048 st415744 = some st417792 := checkedBothPairEvent (st:=415126) (span:=2048) (lo:=830727) (len:=2048) (m:=61) (pack:=0x2e000000bb000000070000006800008d0000001e00005f00690000f10000f5000003000000a7000000180000002e000e0000f100007300000f000000b4) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h419840 : run 2048 st417792 = some st419840 := checkedBothPairEvent (st:=417173) (span:=2048) (lo:=834821) (len:=2048) (m:=55) (pack:=0x840000f10000060000007c0000e70000000700005900100000de00006b000000460000f100000700007c0000f10000340000070000005e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h421888 : run 2048 st419840 = some st421888 := checkedBothPairEvent (st:=419220) (span:=2048) (lo:=838915) (len:=2048) (m:=86) (pack:=0x410000170000000800002300000032000062000017000000970000005700004f00003400002b0000000600006000000058000078002f00000007000000a8000085000010000007000000d500007a000000610000009a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h423936 : run 2048 st421888 = some st423936 := checkedBothPairEvent (st:=421267) (span:=2047) (lo:=843009) (len:=2048) (m:=78) (pack:=0x540000000000060000f100007700000c00000c00002f00000046001b0000002e00001d00007600000033ff00002e00000021000027004200006a0000280000920000960000000e00000097000057) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h425984 : run 2048 st423936 = some st425984 := checkedBothPairEvent (st:=423313) (span:=2048) (lo:=847103) (len:=2049) (m:=66) (pack:=0x64000000b10000340000bb000085000096000000580000fa0000004d000000180000002f0000000a0000005800003e009700002a000000080000cc00000010000088) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h428032 : run 2048 st425984 = some st428032 := checkedBothPairEvent (st:=425360) (span:=2048) (lo:=851199) (len:=2047) (m:=79) (pack:=0x1f0000220000003c000000170000000067000025000034000000004d00008f00001700000046000001ffff00000c00005c0000850000450000003d00006c005a00002900005a000000002f00000057) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h430080 : run 2048 st428032 = some st430080 := checkedBothPairEvent (st:=427407) (span:=2048) (lo:=855291) (len:=2049) (m:=82) (pack:=0x1c00340000850000a000004f00008e000000004d000000a70000001600002e0000002a00001f00b60000580000002f0000001b000000120000b900003d00004600001a00004400004e000009000034000066) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h432128 : run 2048 st430080 = some st432128 := checkedBothPairEvent (st:=429454) (span:=2047) (lo:=859387) (len:=2048) (m:=64) (pack:=0x160000c3001200008d00000097000019000057000000610000e70000000700008500002e009c00002500001b000000940000080000ed0000520000720000002b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h434176 : run 2048 st432128 = some st434176 := checkedBothPairEvent (st:=431500) (span:=2048) (lo:=863481) (len:=2048) (m:=98) (pack:=0x2c00000100000066000006000000100000100000003200000099000f00000600000028000016000000930000006200002f0000006b0000001900002400002000000051000055000035007300002f000000480000bd0000b700000d0000840000002f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h436224 : run 2048 st434176 = some st436224 := checkedBothPairEvent (st:=433547) (span:=2048) (lo:=867575) (len:=2048) (m:=63) (pack:=0x910000360000f2000057000000340037000028000006000000ad00000c0000004600001900006a0000c800000026000007000000c1ff00003300002d000096) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h438272 : run 2048 st436224 = some st438272 := checkedBothPairEvent (st:=435594) (span:=2048) (lo:=871669) (len:=2048) (m:=72) (pack:=0x2900000062000061000000c600003100006100000700003a0000004800001e00ae000016ff0000aa0000610000610000002100006a00008500004600002100001a00002200000003) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h440320 : run 2048 st438272 = some st440320 := checkedBothPairEvent (st:=437641) (span:=2048) (lo:=875763) (len:=2048) (m:=63) (pack:=0x26000000e700006e000026fe0000f10000150003000094ff00000a0000160000000f0000820000006c00005800002b00003500009400002400000900000006) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h442368 : run 2048 st440320 = some st442368 := checkedBothPairEvent (st:=439688) (span:=2048) (lo:=879857) (len:=2048) (m:=64) (pack:=0x3300008500006a0000850000f100003d0000003c0000000e000000320000001c0000b100002300470000a7000000460000850000460000004d000000580000ef) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h444416 : run 2048 st442368 = some st444416 := checkedBothPairEvent (st:=441735) (span:=2047) (lo:=883951) (len:=2049) (m:=73) (pack:=0xb000000720000190000b200007a0000b400008d0000006100001900006a0000710000005f000000000019000012003b00000019000057000022000000730000860086000049000057) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h446464 : run 2048 st444416 = some st446464 := checkedBothPairEvent (st:=443781) (span:=2047) (lo:=888047) (len:=2047) (m:=82) (pack:=0x830000f70000260000f10000420000004000004f0000960000000700008500002b000000210000b700000100360000190000460000003d00005b00000c000056000000003b00000900000055000000000017) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h448512 : run 2048 st446464 = some st448512 := checkedBothPairEvent (st:=445827) (span:=2047) (lo:=892139) (len:=2049) (m:=76) (pack:=0x760000210000006100003d000000b10000b40000b00000000f0000850000100000190000080000ba0000310000120000003d0000720000003000003000600000230000bc00003300003e0002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h450560 : run 2048 st448512 = some st450560 := checkedBothPairEvent (st:=447873) (span:=2047) (lo:=896235) (len:=2048) (m:=75) (pack:=0x3b000058000000960000850000de0000110000c200004900170000360000750000000d000020000000110000a10000003300003300000007000000320000001000009800002000a200007b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h452608 : run 2048 st450560 = some st452608 := checkedBothPairEvent (st:=449919) (span:=2045) (lo:=900329) (len:=2047) (m:=75) (pack:=0x900006200850000980000450000000f00008500001900010000c20000007b0000f100005000001800000b00000c00002d0000c2000022000000720000004d0000003500001b006f000017) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h454656 : run 2048 st452608 = some st454656 := checkedBothPairEvent (st:=451963) (span:=2048) (lo:=904421) (len:=2048) (m:=63) (pack:=0x98006f00008500002b000000c30000310000800000450000009700005e000000ea000000570000003d0000180000e70000000700006a000019000003000066) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h456704 : run 2048 st454656 = some st456704 := checkedBothPairEvent (st:=454010) (span:=2048) (lo:=908515) (len:=2048) (m:=74) (pack:=0x3c0000001800000073000022000030008100000c00005b00000055ff0000003c0000f100008500000000180000f10000060000000e000000050000640000a80000003c00000007000055) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h458752 : run 2048 st456704 = some st458752 := checkedBothPairEvent (st:=456057) (span:=2047) (lo:=912609) (len:=2048) (m:=87) (pack:=0xec0000000000160000001000008f00060000000800005b000049000000001000003500001900003300008f00006000007c000000f90000030000007f00000c00002d0000000000a70000000700006a00001900006f0020) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h460800 : run 2048 st458752 = some st460800 := checkedBothPairEvent (st:=458103) (span:=2048) (lo:=916703) (len:=2048) (m:=83) (pack:=0x21000000840000d5000000190000460000003c00000900a500002600001900002b000061000000570000007300004200005b00004f0000009f00005700002c000001000000300000610000001f00003600007a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h462848 : run 2048 st460800 = some st462848 := checkedBothPairEvent (st:=460150) (span:=2048) (lo:=920797) (len:=2049) (m:=68) (pack:=0x34ff0000002b00003500450000005800003d000033002d0000005dff0000220000000b00002f0000006200002900003400004f0000f10000100000007200001c000000b1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h464896 : run 2048 st462848 = some st464896 := checkedBothPairEvent (st:=462197) (span:=2049) (lo:=924893) (len:=2047) (m:=73) (pack:=0x6d0000a4000000460000b20000009400007f003400000f00000061000000680000001000002a0000005800007f0000006f00001f000000a30000cd00000f0000001600004900000028) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h466944 : run 2048 st464896 = some st466944 := checkedBothPairEvent (st:=464245) (span:=2048) (lo:=928985) (len:=2049) (m:=67) (pack:=0x520000002a00006000000061000000170000e900003400008600006900002a006200000055ff00008500006a000085000061000000180000330000002f00000c000038) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h468992 : run 2048 st466944 = some st468992 := checkedBothPairEvent (st:=466292) (span:=2047) (lo:=933081) (len:=2048) (m:=75) (pack:=0x440000f10000eb0000002f000000580000850000d80008000006000000060000200000005e000000010000b300190000003d00004e0000a800001200003300001900006100000006000072) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h471040 : run 2048 st468992 = some st471040 := checkedBothPairEvent (st:=468338) (span:=2048) (lo:=937175) (len:=2048) (m:=91) (pack:=0x5a0000210000009d00000012000057000000a00000002a00002b0000004d000000400000002f00000085000057000051000f000000610000000e0000002b0000b80000390000330000400000280000060000001b000000ca000041) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h473088 : run 2048 st471040 = some st473088 := checkedBothPairEvent (st:=470385) (span:=2047) (lo:=941269) (len:=2048) (m:=97) (pack:=0x1f0000f100005b0000160000000100002800003500006a008e000007000000210000350000330000220000006000003500004e00001900002000001a000000030054000000130000030000008d0000570000009700008500006100002f00000002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h475136 : run 2048 st473088 = some st475136 := checkedBothPairEvent (st:=472431) (span:=2047) (lo:=945363) (len:=2048) (m:=78) (pack:=0x500000520000310000d6000019000034000014ff00003e0000090000070000280000a8ff00000015002e000000b30000100000003400220000570000070000005800000a00002800002b00000038) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h477184 : run 2048 st475136 = some st477184 := checkedBothPairEvent (st:=474477) (span:=2049) (lo:=949457) (len:=2049) (m:=46) (pack:=0xee0000c300000018000086000000960000f100005b0000280000190000d6000034000023002200000081ff0000a1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h479232 : run 2048 st477184 = some st479232 := checkedBothPairEvent (st:=476525) (span:=2048) (lo:=953553) (len:=2047) (m:=70) (pack:=0x7c000007000021000024000043ff00007b0000006500000c00008500008e00000057000000060000e700003e00006c001900003300005e0000001b000000008d000085000003) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h481280 : run 2048 st479232 = some st481280 := checkedBothPairEvent (st:=478572) (span:=2048) (lo:=957645) (len:=2049) (m:=51) (pack:=0x5d0000b20000220000f100008500009700005800007c0000d6000000680000003d0000cc00090000a9000000b2000018000009) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h483328 : run 2048 st481280 = some st483328 := checkedBothPairEvent (st:=480619) (span:=2047) (lo:=961741) (len:=2048) (m:=84) (pack:=0x4e0000003d0000003c0000008c0000000200004900000900003400002100000098001900005800000005ff00003300003900300000f100008500006e000016001700001c0000330000200000000000180000008a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h485376 : run 2048 st483328 = some st485376 := checkedBothPairEvent (st:=482665) (span:=2047) (lo:=965835) (len:=2048) (m:=72) (pack:=0x380000100000004900000d00000e00000024ff000030007c00007b0000002800004900004bff000000b200005f0000000000fa00000f000000220000060035000000000095000012) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h487424 : run 2048 st485376 = some st487424 := checkedBothPairEvent (st:=484711) (span:=2047) (lo:=969929) (len:=2048) (m:=73) (pack:=0x690000a100003f0000280000004600003d00001100000f000000940000360000f20000330000d600003600001500000000a000006a0000190000d7002400450000340000070000000d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h489472 : run 2048 st487424 = some st489472 := checkedBothPairEvent (st:=486757) (span:=2047) (lo:=974023) (len:=2048) (m:=82) (pack:=0x1300008500004400001200002b00000f0000002300002f0000002e00000000560000a00000460000005800004f0000b400007c00007b003400003d0000008200002d000019000000b100000061002b00001c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h491520 : run 2048 st489472 = some st491520 := checkedBothPairEvent (st:=488803) (span:=2047) (lo:=978117) (len:=2049) (m:=56) (pack:=0x41001e0000c200002d00003500004e0000720000007c0000a40000002f00000027ff0000f0000000850000d600001900003c000000810002) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h493568 : run 2048 st491520 = some st493568 := checkedBothPairEvent (st:=490849) (span:=2047) (lo:=982213) (len:=2047) (m:=86) (pack:=0x700006e0000070007000000320000005800006b008500004100002f00000011000dff00004f0000f100008500004f00009f00001100000000000500002f0000005300002d00005600003c000000070000002100000a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h495616 : run 2048 st493568 = some st495616 := checkedBothPairEvent (st:=492895) (span:=2047) (lo:=986305) (len:=2049) (m:=62) (pack:=0x6f000000001600310072000019000037000030000000f100005200007900007a00008f0000002200008d0000006100000c000022000000520000f10000e8) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h497664 : run 2048 st495616 = some st497664 := checkedBothPairEvent (st:=494941) (span:=2048) (lo:=990401) (len:=2048) (m:=73) (pack:=0x80000007c00003400003300000071000000007c0000850000a000001700002b00002200000000000f0000001600005b0000440000ab0000570000005800006b0000de0000f1000014) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h499712 : run 2048 st497664 = some st499712 := checkedBothPairEvent (st:=496988) (span:=2048) (lo:=994495) (len:=2048) (m:=80) (pack:=0x690000790000001800000023001a00001b0000002f0000005700000097000022000000c20000008e0000520000170000180000720000fc0000002100002b0000a300001f00003100005200004b00001d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h501760 : run 2048 st499712 = some st501760 := checkedBothPairEvent (st:=499035) (span:=2048) (lo:=998589) (len:=2048) (m:=95) (pack:=0x3600002b00008d0000000700000056002f00003b0000220000005f0000003400002a0000008d000000100000005800000e0000007700006b00000000009800000a0000003000007a0000360000850000280000280000009c00002a00000027) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h503808 : run 2048 st501760 = some st503808 := checkedBothPairEvent (st:=501082) (span:=2046) (lo:=1002683) (len:=2048) (m:=90) (pack:=0x2f0000009400007e0000000034004200000d00002000000019002a0000000000001f00002200000036000030000000570000008e00004d000036000058000000960000850000950000000008000026000026000007000029ff) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h505856 : run 2048 st503808 = some st505856 := checkedBothPairEvent (st:=503127) (span:=2048) (lo:=1006777) (len:=2049) (m:=59) (pack:=0x3d000068ff00490000310000920000005c0000fd000000490000480000006900005b0000820000000f000061000000210000f100004600003000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h507904 : run 2048 st505856 = some st507904 := checkedBothPairEvent (st:=505174) (span:=2049) (lo:=1010873) (len:=2048) (m:=56) (pack:=0x63ff000066006f0000de000062000007000000570000004d000000070000c20000370000009600002a000000c4000085000007000000a800) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h509952 : run 2048 st507904 = some st509952 := checkedBothPairEvent (st:=507222) (span:=2048) (lo:=1014967) (len:=2048) (m:=65) (pack:=0x5b0000280000f100006f00ad000000580000220000004500003b000008000000a90000860000b1000000000000390000340000650000002700009e00002d00009d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h512000 : run 2048 st509952 = some st512000 := checkedBothPairEvent (st:=509269) (span:=2048) (lo:=1019061) (len:=2048) (m:=56) (pack:=0x9b0000850000220000003b00002a00002e000020000001001000008e000070ff0000a8000000460000850000530000000100009800007bff) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h514048 : run 2048 st512000 = some st514048 := checkedBothPairEvent (st:=511316) (span:=2047) (lo:=1023155) (len:=2048) (m:=58) (pack:=0x6000004e00000800006200190000d000000f00140000370000002b00008500001c0000ef0000850000f10000a80000007d000040000093000056) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h516096 : run 2048 st514048 = some st516096 := checkedBothPairEvent (st:=513362) (span:=2047) (lo:=1027249) (len:=2049) (m:=77) (pack:=0xad00002100000007000000320000002700002f0000900000000a00020000210049000000f70000007c0000600000170000006700000c0000850000f10000320000003000002f0000003d0000c7) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h518144 : run 2048 st516096 = some st518144 := checkedBothPairEvent (st:=515408) (span:=2048) (lo:=1031345) (len:=2048) (m:=88) (pack:=0x690000003000920000190000610000000600006b000019002d00003b0000600000006100000017000020ff0000210000006200005f00000000000500005b0000280000210000002e00001100008100000022000085000044) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h520192 : run 2048 st518144 = some st520192 := checkedBothPairEvent (st:=517455) (span:=2047) (lo:=1035439) (len:=2048) (m:=84) (pack:=0x200008400000600000068000000490000170000c4000000001e00000000220000f100006f002f000000610000001700000000140000001700000c0000850000ad000000410000e700002300008100000300002e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h522240 : run 2048 st520192 = some st522240 := checkedBothPairEvent (st:=519501) (span:=2047) (lo:=1039533) (len:=2048) (m:=74) (pack:=0xacff00003400006c00060000002a0000350000000b00005c00003c000000b20000610000005dff00003d00000700000018000000320000005f0000360000290000003e000019000069) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h524288 : run 2048 st522240 = some st524288 := checkedBothPairEvent (st:=521547) (span:=2049) (lo:=1043627) (len:=2048) (m:=86) (pack:=0x2e00009f0000570000110000120000003a00003400002b0000005700000800c8000026000000610000110000870000cb00002b0000340000002f000000520000340000850000190000610000004d0000002200005200) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h526336 : run 2048 st524288 = some st526336 := checkedBothPairEvent (st:=523595) (span:=2048) (lo:=1047721) (len:=2049) (m:=70) (pack:=0x7000000016ff0000190000ae000600001f00005200003100003c0000003a0000000000730000b2000095000059000000580000190000d60000850000090000003800000a003d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h528384 : run 2048 st526336 = some st528384 := checkedBothPairEvent (st:=525642) (span:=2048) (lo:=1051817) (len:=2047) (m:=87) (pack:=0x80000350000190000330000140000040000a000004f0000850000270000002bff000007000058000000570000003c00006a000018000000a100004900000300001000000000f80000310000530000220000000f000041) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h530432 : run 2048 st528384 = some st530432 := checkedBothPairEvent (st:=527689) (span:=2048) (lo:=1055909) (len:=2049) (m:=71) (pack:=0xbb000000030000850000340000bb000008001900000045000007000056000000000800008400008500003400001900003000002f0000003c000003ff000000fa00007300000073) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h532480 : run 2048 st530432 = some st532480 := checkedBothPairEvent (st:=529736) (span:=2048) (lo:=1060005) (len:=2048) (m:=88) (pack:=0x6b0000190000370000790000080000180000d8000f0000007200003d000000440000003e0000cd00001a00003a00000000000f00001900000c00002e000000b200007c000022000000c20000005f00003600000700000026) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h534528 : run 2048 st532480 = some st534528 := checkedBothPairEvent (st:=531783) (span:=2048) (lo:=1064099) (len:=2048) (m:=45) (pack:=0x810000190000006900001eff003f0000d7000018000043ff00003c00000011000001ffff00009800005700001a) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h536576 : run 2048 st534528 = some st536576 := checkedBothPairEvent (st:=533830) (span:=2047) (lo:=1068193) (len:=2049) (m:=75) (pack:=0x5000001000004f00000018006b0000720000002f00000030000f0000001e0000f50000f100000f0000007300007b0000002f00000041000050001900006a0000850000070000007b000070) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h538624 : run 2048 st536576 = some st538624 := checkedBothPairEvent (st:=535876) (span:=2048) (lo:=1072289) (len:=2047) (m:=84) (pack:=0x2e0000002b0000520000006c000089000000450000060063000045000000040000005100004f000006000000110000620000000400008e000061000012ff00006e0000007b0000190000d0000000000038000008) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h540672 : run 2048 st538624 = some st540672 := checkedBothPairEvent (st:=537923) (span:=2048) (lo:=1076381) (len:=2049) (m:=68) (pack:=0x220000610000002600003000000e000000220000c6002600003800000033000085000006000000e800006fff0000008e00002200002f0000009b00003c00000046000095) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h542720 : run 2048 st540672 = some st542720 := checkedBothPairEvent (st:=539970) (span:=2047) (lo:=1080477) (len:=2048) (m:=81) (pack:=0x1d00000f000000220000850000c40000001900190000006000009800005700006b000018000027000000e300000a0000007800002a00000060000000006000007d00610000000e0000006a000019000048) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h544768 : run 2048 st542720 = some st544768 := checkedBothPairEvent (st:=542016) (span:=2048) (lo:=1084571) (len:=2048) (m:=61) (pack:=0x8400006a0000a500770000003d000019000061000000060000280000c70000c4000000a50000002500004bff000000180000009700003b00004400001b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h546816 : run 2048 st544768 = some st546816 := checkedBothPairEvent (st:=544063) (span:=2045) (lo:=1088665) (len:=2049) (m:=73) (pack:=0x200000b00c000009c0038000000d600002f0000002e00000000960000002a00001a00630000170000003c0000230000e800000f0000b10000002b0000de00000010000085000001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h548864 : run 2048 st546816 = some st548864 := checkedBothPairEvent (st:=546107) (span:=2049) (lo:=1092761) (len:=2047) (m:=78) (pack:=0xe600004f000009000d00000000000f0000000700007300007c0000100000e5ff00000400000000002d00005f0000003c00000021000085000007000000e200000300006e0000a300001300000400) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h550912 : run 2048 st548864 = some st550912 := checkedBothPairEvent (st:=548155) (span:=2048) (lo:=1096853) (len:=2049) (m:=69) (pack:=0x480000003c00000022000063000b0000650000210000002e000067000043ff0000f100000c000077000017000000000004000000a00000002b0000de0000001eff0000000b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h552960 : run 2048 st550912 = some st552960 := checkedBothPairEvent (st:=550202) (span:=2048) (lo:=1100949) (len:=2048) (m:=66) (pack:=0x5200006e00001800f000007700006000006a00001e00006500001a00000400001700006600005f000000610000002b0000850000f100007a0000000000c20000000f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h555008 : run 2048 st552960 = some st555008 := checkedBothPairEvent (st:=552249) (span:=2047) (lo:=1105043) (len:=2048) (m:=95) (pack:=0x6b00001a00001a000f000000a9000019000000440000002f0000002d00000000004e0000b200003400000e00006b0000000c0000650000850000440000a600001f00000e0000006200001000005000002f0000004a007b0000000f0000002f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h557056 : run 2048 st555008 = some st557056 := checkedBothPairEvent (st:=554295) (span:=2047) (lo:=1109137) (len:=2049) (m:=73) (pack:=0x6700290000002d0000000000040000005900f1000058000000ad0000ef0000000300001a0000300000220000006b000000100000850000280000370000008d00002fff000000000045) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h559104 : run 2048 st557056 = some st559104 := checkedBothPairEvent (st:=556341) (span:=2047) (lo:=1113233) (len:=2047) (m:=78) (pack:=0x25003c00008c0000d80000002b00008e0000006000002a00000058000022000000730000570000de00006200000800100000850000ed00000200002100000049000008000015000000000f00001d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h561152 : run 2048 st559104 = some st561152 := checkedBothPairEvent (st:=558387) (span:=2047) (lo:=1117325) (len:=2049) (m:=65) (pack:=0x9200003600002a0000002f0000002600005000e200002800000500000000000f0000d600005b0041ff000000320000001000007e000000700000860000f0000008) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h563200 : run 2048 st561152 = some st563200 := checkedBothPairEvent (st:=560433) (span:=2048) (lo:=1121421) (len:=2048) (m:=80) (pack:=0x2b000000180000002b0000f10000520000ef0000ba00000200000f000000c600002f0000008400003b000000005000000c0000360000001900004400000000003c00005200009d00002a00000047001e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h565248 : run 2048 st563200 = some st565248 := checkedBothPairEvent (st:=562480) (span:=2047) (lo:=1125515) (len:=2048) (m:=82) (pack:=0x270000000b0000220000004900008500007c0000007200008500003c0000009700008500009f0000006b00001a00003c0000002100000700003600009e00001900003d00006100000065000400004e000011) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h567296 : run 2048 st565248 = some st567296 := checkedBothPairEvent (st:=564526) (span:=2048) (lo:=1129609) (len:=2049) (m:=82) (pack:=0x1a0000000f00003d000036000094000000220000850000430000000000a900002100000047000072000000a800007300002d00004c0000005e0000001200007f0000000300002b0000c4000003006600004c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h569344 : run 2048 st567296 = some st569344 := checkedBothPairEvent (st:=566573) (span:=2047) (lo:=1133705) (len:=2047) (m:=70) (pack:=0x4700003900009f0000100000003f00009d000031000052000058000000960000f5000000c50000003f00001a00001900004f001700003600008f001a00001100003c00000097) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h571392 : run 2048 st569344 = some st571392 := checkedBothPairEvent (st:=568619) (span:=2048) (lo:=1137797) (len:=2049) (m:=78) (pack:=0x60000003d0000220000009400003600003100005200006b00008400000e0000ad00001700004f00003c000035000000005f0000f10000070000007b0000750005000000df000046000000000026) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h573440 : run 2048 st571392 = some st573440 := checkedBothPairEvent (st:=570666) (span:=2048) (lo:=1141893) (len:=2048) (m:=77) (pack:=0x5c00008500001900003000002f000000720000520000790000010000a10000001e00000f00000035ff0000000000600000520000de003f0000001800000013000038000000220000720000006c) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h575488 : run 2048 st573440 = some st575488 := checkedBothPairEvent (st:=572713) (span:=2049) (lo:=1145987) (len:=2048) (m:=85) (pack:=0x900000002f000000a000002a000000c400006e00000b0000000600000057000000180000007b00001b000015000014000000570000f100005b0000160000001000c20000870000070000002100003500005b000001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h577536 : run 2048 st575488 = some st577536 := checkedBothPairEvent (st:=574761) (span:=2047) (lo:=1150081) (len:=2049) (m:=88) (pack:=0x17000002000000430000007600004e00001f0000280000a6000025000000c900001900000700000018000000440000006100008e00008600007a005a0000210000006100008d000000250000003900000600007d000013) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h579584 : run 2048 st577536 = some st579584 := checkedBothPairEvent (st:=576807) (span:=2049) (lo:=1154177) (len:=2048) (m:=75) (pack:=0x43ff0060000000190000580000860019000000c20000003a00000000005800007c0000007200001b0069000042000000440000001a0000006400002d000000550000670000003700003000) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h581632 : run 2048 st579584 = some st581632 := checkedBothPairEvent (st:=578855) (span:=2046) (lo:=1158271) (len:=2048) (m:=69) (pack:=0x1300001900001b002a0000a90000960000003d0000ec0000030000850000a000004f000059000f0000000700005e00000200008400000e00006500150000ef0000a6000013) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h583680 : run 2048 st581632 = some st583680 := checkedBothPairEvent (st:=580900) (span:=2048) (lo:=1162365) (len:=2048) (m:=58) (pack:=0x4400006a0000a9000000210000c50000100000003f000017000093ff00000c003800008f000010000037ff000000b400000f00000018000000b1) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h585728 : run 2048 st583680 = some st585728 := checkedBothPairEvent (st:=582947) (span:=2048) (lo:=1166459) (len:=2048) (m:=63) (pack:=0x20ff0000000a0000a60000c300000074000000320000002200003d0000001700001f005d00006000000011ff00008a000021000000cd00007c000007000041) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h587776 : run 2048 st585728 = some st587776 := checkedBothPairEvent (st:=584994) (span:=2049) (lo:=1170553) (len:=2049) (m:=81) (pack:=0xa0000150000d500000f000000df00002a000000580000f100000800100000570000005f00000000002f0000db00001800006e0000380000004600001a0000570000000f00003d00003c0000007300002b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h589824 : run 2048 st587776 = some st589824 := checkedBothPairEvent (st:=587042) (span:=2047) (lo:=1174649) (len:=2048) (m:=67) (pack:=0x4700000007000000c50000001700007b0000610000007b000000000e000051004bff00000045000019000023000052005f00001b00006800008e000061000095000070) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h591872 : run 2048 st589824 = some st591872 := checkedBothPairEvent (st:=589088) (span:=2047) (lo:=1178743) (len:=2048) (m:=80) (pack:=0x67000035000044000000490000002f000000970000220000004500000f005f00003000000e0000002200000a000000001aff0000ba00001a000097000000b10000001800000011008100006d0000004f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h593920 : run 2048 st591872 = some st593920 := checkedBothPairEvent (st:=591134) (span:=2049) (lo:=1182837) (len:=2049) (m:=69) (pack:=0x88ff00001900005000150000490000002200008500006b000084000021000000600000007b00005d0000009b0000f100003d00004600002a0000004600000014) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h595968 : run 2048 st593920 = some st595968 := checkedBothPairEvent (st:=593182) (span:=2048) (lo:=1186933) (len:=2047) (m:=75) (pack:=0xc0000730000000f00007000006d000000000f000057000000d80000cb0000f1000019000030000026000007000000060000280000c70000c40000001b0000002f000000e8000002000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h598016 : run 2048 st595968 = some st598016 := checkedBothPairEvent (st:=595229) (span:=2045) (lo:=1191025) (len:=2049) (m:=62) (pack:=0x1d00cd007b000022000000aa000600003500340000e800000006000050000033000007000000e70000190000bc00004e00007c000000570000970000004b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h600064 : run 2048 st598016 = some st600064 := checkedBothPairEvent (st:=597273) (span:=2048) (lo:=1195121) (len:=2048) (m:=64) (pack:=0x2b00000c000023004500000079ff0000f00000a20000c10000002d00001900001600002e0000002100000f0000007300006b0000006e0000006c000084000075) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h602112 : run 2048 st600064 = some st602112 := checkedBothPairEvent (st:=599320) (span:=2048) (lo:=1199215) (len:=2048) (m:=73) (pack:=0xd6000022000000570000690000005f000049004400000000000600008a00006500006300003c000021000000580000730000d600003400009600000058000036000077000000000004) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h604160 : run 2048 st602112 = some st604160 := checkedBothPairEvent (st:=601367) (span:=2048) (lo:=1203309) (len:=2049) (m:=68) (pack:=0x1500007300001000005000009400000900002400000094000061000000490000930000f100008500006000008f0000350000300000da00004e00001900001e001500001b) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h606208 : run 2048 st604160 = some st606208 := checkedBothPairEvent (st:=603414) (span:=2048) (lo:=1207405) (len:=2048) (m:=77) (pack:=0x220000002100006a00007c000000a8000007000000cc00007300007c00004e000000190000100000070000d60000190000140000002f00000093000000100000a300005b000024009100000032) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h608256 : run 2048 st606208 = some st608256 := checkedBothPairEvent (st:=605461) (span:=2048) (lo:=1211499) (len:=2048) (m:=56) (pack:=0xda0000000b0000300000ba0000a000004f00007200000000000e0000f1000058000000ad0000f500001a00003d006d00002900008500003f) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h610304 : run 2048 st608256 = some st610304 := checkedBothPairEvent (st:=607508) (span:=2046) (lo:=1215593) (len:=2048) (m:=76) (pack:=0x5700004f00005000002a0000000800006200002f0000005a00006b00f10000730000000f00009a0000550000b100000051005700001a0000160000005000001000005f00000000007b000029) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h612352 : run 2048 st610304 = some st612352 := checkedBothPairEvent (st:=609553) (span:=2048) (lo:=1219687) (len:=2048) (m:=77) (pack:=0x100002f0000001d00000f000000004400000000009500001000000021000046000027000053000033000000620000f100007c0000004700001a00002800008400510000b8ff00000045000049) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h614400 : run 2048 st612352 = some st614400 := checkedBothPairEvent (st:=611600) (span:=2045) (lo:=1223781) (len:=2049) (m:=65) (pack:=0xb900003d000057000000070000002aff0000003000001900004600000058000033000072000000070000000600008600a10028002700f20000330000f1000033) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h616448 : run 2048 st614400 = some st616448 := checkedBothPairEvent (st:=613644) (span:=2049) (lo:=1227877) (len:=2048) (m:=90) (pack:=0x6400002b0000004d0000004400002d0000330000500000730000007b0000450000003d00006e00004b00360000220000006b0000009400001700003e00000007000000720000510000005e0000003c0000580000002a00003600) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h618496 : run 2048 st616448 = some st618496 := checkedBothPairEvent (st:=615692) (span:=2048) (lo:=1231971) (len:=2048) (m:=90) (pack:=0xcb000034000086000019000018000034000056000000000100002800006a000007000000570000001700000000001b0000005300007b0000001f00002e00000008000057000000600000f10000520000170000180000f1000021) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h620544 : run 2048 st618496 = some st620544 := checkedBothPairEvent (st:=617739) (span:=2048) (lo:=1236065) (len:=2049) (m:=80) (pack:=0x6a00006c000000df0000350000006a0000003900000010000008002c00000093000000c600004e0000f100001900004f00001000000006000024000000c90000002300003b000000610000001700001e) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h622592 : run 2048 st620544 = some st622592 := checkedBothPairEvent (st:=619786) (span:=2048) (lo:=1240161) (len:=2048) (m:=69) (pack:=0xd0000004e0000007c0000f00000003000770000009600000019000046000000060000340000f10000850000070000008500006000005c00000042000033000000bb000045) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h624640 : run 2048 st622592 = some st624640 := checkedBothPairEvent (st:=621833) (span:=2047) (lo:=1244255) (len:=2048) (m:=72) (pack:=0x90000007c006a00000f000000420063ff0000002a00008100006e00000b000078000019000000190000ba000084000000220000003c00000015ff00001c00004d00004600000001) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h626688 : run 2048 st624640 = some st626688 := checkedBothPairEvent (st:=623879) (span:=2048) (lo:=1248349) (len:=2048) (m:=62) (pack:=0x8c001000008400003700004d0000008500008e0000003300002b000090ff0000006d00005700006200003400002b0000005700004f0000a000005b00000d) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h628225 : run 1537 st626688 = some st628225 := checkedBothPairEvent (st:=625926) (span:=1538) (lo:=1252443) (len:=1537) (m:=46) (pack:=0x440000030000520000b80000f100006a00005000003300003d00000045000006000000da00000c0000860000bf) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem h628226 : run 1 st628225 = some st628226 := checkedBothPairEvent (st:=627463) (span:=1) (lo:=1255515) (len:=1) (m:=1) (pack:=0x0) (by decide) (by decide +kernel) (by decide +kernel)
theorem exactPrefix : run 628225 st0 = some st628225 := (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h2048 h4096) (mergeRuns h6144 h8192)) (mergeRuns (mergeRuns h10240 h12288) (mergeRuns h14336 (mergeRuns h16384 h18432)))) (mergeRuns (mergeRuns (mergeRuns h20480 h22528) (mergeRuns h24576 (mergeRuns h26624 h28672))) (mergeRuns (mergeRuns h30720 h32768) (mergeRuns h34816 (mergeRuns h36864 h38912))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h40960 h43008) (mergeRuns h45056 h47104)) (mergeRuns (mergeRuns h49152 h51200) (mergeRuns h53248 (mergeRuns h55296 h57344)))) (mergeRuns (mergeRuns (mergeRuns h59392 h61440) (mergeRuns h63488 (mergeRuns h65536 h67584))) (mergeRuns (mergeRuns h69632 h71680) (mergeRuns h73728 (mergeRuns h75776 h77824)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h79872 h81920) (mergeRuns h83968 h86016)) (mergeRuns (mergeRuns h88064 h90112) (mergeRuns h92160 (mergeRuns h94208 h96256)))) (mergeRuns (mergeRuns (mergeRuns h98304 h100352) (mergeRuns h102400 (mergeRuns h104448 h106496))) (mergeRuns (mergeRuns h108544 h110592) (mergeRuns h112640 (mergeRuns h114688 h116736))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h118784 h120832) (mergeRuns h122880 h124928)) (mergeRuns (mergeRuns h126976 h129024) (mergeRuns h131072 (mergeRuns h133120 h135168)))) (mergeRuns (mergeRuns (mergeRuns h137216 h139264) (mergeRuns h141312 (mergeRuns h143360 h145408))) (mergeRuns (mergeRuns h147456 h149504) (mergeRuns h151552 (mergeRuns h153600 h155648))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h157696 h159744) (mergeRuns h161792 h163840)) (mergeRuns (mergeRuns h165888 h167936) (mergeRuns h169984 (mergeRuns h172032 h174080)))) (mergeRuns (mergeRuns (mergeRuns h176128 h178176) (mergeRuns h180224 (mergeRuns h182272 h184320))) (mergeRuns (mergeRuns h186368 h188416) (mergeRuns h190464 (mergeRuns h192512 h194560))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h196608 h198656) (mergeRuns h200704 h202752)) (mergeRuns (mergeRuns h204800 h206848) (mergeRuns h208896 (mergeRuns h210944 h212992)))) (mergeRuns (mergeRuns (mergeRuns h215040 h217088) (mergeRuns h219136 (mergeRuns h221184 h223232))) (mergeRuns (mergeRuns h225280 h227328) (mergeRuns h229376 (mergeRuns h231424 h233472)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h235520 h237568) (mergeRuns h239616 h241664)) (mergeRuns (mergeRuns h243712 h245760) (mergeRuns h247808 (mergeRuns h249856 h251904)))) (mergeRuns (mergeRuns (mergeRuns h253952 h256000) (mergeRuns h258048 (mergeRuns h260096 h262144))) (mergeRuns (mergeRuns h264192 h266240) (mergeRuns h268288 (mergeRuns h270336 h272384))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h274432 h276480) (mergeRuns h278528 (mergeRuns h280576 h282624))) (mergeRuns (mergeRuns h284672 h286720) (mergeRuns h288768 (mergeRuns h290816 h292864)))) (mergeRuns (mergeRuns (mergeRuns h294912 h296960) (mergeRuns h299008 (mergeRuns h301056 h303104))) (mergeRuns (mergeRuns h305152 h307200) (mergeRuns h309248 (mergeRuns h311296 h313344)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h315392 h317440) (mergeRuns h319488 h321536)) (mergeRuns (mergeRuns h323584 h325632) (mergeRuns h327680 (mergeRuns h329728 h331776)))) (mergeRuns (mergeRuns (mergeRuns h333824 h335872) (mergeRuns h337920 (mergeRuns h339968 h342016))) (mergeRuns (mergeRuns h344064 h346112) (mergeRuns h348160 (mergeRuns h350208 h352256))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h354304 h356352) (mergeRuns h358400 h360448)) (mergeRuns (mergeRuns h362496 h364544) (mergeRuns h366592 (mergeRuns h368640 h370688)))) (mergeRuns (mergeRuns (mergeRuns h372736 h374784) (mergeRuns h376832 (mergeRuns h378880 h380928))) (mergeRuns (mergeRuns h382976 h385024) (mergeRuns h387072 (mergeRuns h389120 h391168)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h393216 h395264) (mergeRuns h397312 h399360)) (mergeRuns (mergeRuns h401408 h403456) (mergeRuns h405504 (mergeRuns h407552 h409600)))) (mergeRuns (mergeRuns (mergeRuns h411648 h413696) (mergeRuns h415744 (mergeRuns h417792 h419840))) (mergeRuns (mergeRuns h421888 h423936) (mergeRuns h425984 (mergeRuns h428032 h430080))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h432128 h434176) (mergeRuns h436224 (mergeRuns h438272 h440320))) (mergeRuns (mergeRuns h442368 h444416) (mergeRuns h446464 (mergeRuns h448512 h450560)))) (mergeRuns (mergeRuns (mergeRuns h452608 h454656) (mergeRuns h456704 (mergeRuns h458752 h460800))) (mergeRuns (mergeRuns h462848 h464896) (mergeRuns h466944 (mergeRuns h468992 h471040))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h473088 h475136) (mergeRuns h477184 h479232)) (mergeRuns (mergeRuns h481280 h483328) (mergeRuns h485376 (mergeRuns h487424 h489472)))) (mergeRuns (mergeRuns (mergeRuns h491520 h493568) (mergeRuns h495616 (mergeRuns h497664 h499712))) (mergeRuns (mergeRuns h501760 h503808) (mergeRuns h505856 (mergeRuns h507904 h509952))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h512000 h514048) (mergeRuns h516096 h518144)) (mergeRuns (mergeRuns h520192 h522240) (mergeRuns h524288 (mergeRuns h526336 h528384)))) (mergeRuns (mergeRuns (mergeRuns h530432 h532480) (mergeRuns h534528 (mergeRuns h536576 h538624))) (mergeRuns (mergeRuns h540672 h542720) (mergeRuns h544768 (mergeRuns h546816 h548864)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h550912 h552960) (mergeRuns h555008 h557056)) (mergeRuns (mergeRuns h559104 h561152) (mergeRuns h563200 (mergeRuns h565248 h567296)))) (mergeRuns (mergeRuns (mergeRuns h569344 h571392) (mergeRuns h573440 (mergeRuns h575488 h577536))) (mergeRuns (mergeRuns h579584 h581632) (mergeRuns h583680 (mergeRuns h585728 h587776))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h589824 h591872) (mergeRuns h593920 (mergeRuns h595968 h598016))) (mergeRuns (mergeRuns h600064 h602112) (mergeRuns h604160 (mergeRuns h606208 h608256)))) (mergeRuns (mergeRuns (mergeRuns h610304 h612352) (mergeRuns h614400 (mergeRuns h616448 h618496))) (mergeRuns (mergeRuns h620544 h622592) (mergeRuns h624640 (mergeRuns h626688 h628225)))))))))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exactReplay : run 628226 st0 = some st628226 := (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h2048 h4096) (mergeRuns h6144 h8192)) (mergeRuns (mergeRuns h10240 h12288) (mergeRuns h14336 (mergeRuns h16384 h18432)))) (mergeRuns (mergeRuns (mergeRuns h20480 h22528) (mergeRuns h24576 (mergeRuns h26624 h28672))) (mergeRuns (mergeRuns h30720 h32768) (mergeRuns h34816 (mergeRuns h36864 h38912))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h40960 h43008) (mergeRuns h45056 h47104)) (mergeRuns (mergeRuns h49152 h51200) (mergeRuns h53248 (mergeRuns h55296 h57344)))) (mergeRuns (mergeRuns (mergeRuns h59392 h61440) (mergeRuns h63488 (mergeRuns h65536 h67584))) (mergeRuns (mergeRuns h69632 h71680) (mergeRuns h73728 (mergeRuns h75776 h77824)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h79872 h81920) (mergeRuns h83968 h86016)) (mergeRuns (mergeRuns h88064 h90112) (mergeRuns h92160 (mergeRuns h94208 h96256)))) (mergeRuns (mergeRuns (mergeRuns h98304 h100352) (mergeRuns h102400 (mergeRuns h104448 h106496))) (mergeRuns (mergeRuns h108544 h110592) (mergeRuns h112640 (mergeRuns h114688 h116736))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h118784 h120832) (mergeRuns h122880 (mergeRuns h124928 h126976))) (mergeRuns (mergeRuns h129024 h131072) (mergeRuns h133120 (mergeRuns h135168 h137216)))) (mergeRuns (mergeRuns (mergeRuns h139264 h141312) (mergeRuns h143360 (mergeRuns h145408 h147456))) (mergeRuns (mergeRuns h149504 h151552) (mergeRuns h153600 (mergeRuns h155648 h157696))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h159744 h161792) (mergeRuns h163840 h165888)) (mergeRuns (mergeRuns h167936 h169984) (mergeRuns h172032 (mergeRuns h174080 h176128)))) (mergeRuns (mergeRuns (mergeRuns h178176 h180224) (mergeRuns h182272 (mergeRuns h184320 h186368))) (mergeRuns (mergeRuns h188416 h190464) (mergeRuns h192512 (mergeRuns h194560 h196608))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h198656 h200704) (mergeRuns h202752 h204800)) (mergeRuns (mergeRuns h206848 h208896) (mergeRuns h210944 (mergeRuns h212992 h215040)))) (mergeRuns (mergeRuns (mergeRuns h217088 h219136) (mergeRuns h221184 (mergeRuns h223232 h225280))) (mergeRuns (mergeRuns h227328 h229376) (mergeRuns h231424 (mergeRuns h233472 h235520)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h237568 h239616) (mergeRuns h241664 h243712)) (mergeRuns (mergeRuns h245760 h247808) (mergeRuns h249856 (mergeRuns h251904 h253952)))) (mergeRuns (mergeRuns (mergeRuns h256000 h258048) (mergeRuns h260096 (mergeRuns h262144 h264192))) (mergeRuns (mergeRuns h266240 h268288) (mergeRuns h270336 (mergeRuns h272384 h274432))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h276480 h278528) (mergeRuns h280576 (mergeRuns h282624 h284672))) (mergeRuns (mergeRuns h286720 h288768) (mergeRuns h290816 (mergeRuns h292864 h294912)))) (mergeRuns (mergeRuns (mergeRuns h296960 h299008) (mergeRuns h301056 (mergeRuns h303104 h305152))) (mergeRuns (mergeRuns h307200 h309248) (mergeRuns h311296 (mergeRuns h313344 h315392)))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h317440 h319488) (mergeRuns h321536 h323584)) (mergeRuns (mergeRuns h325632 h327680) (mergeRuns h329728 (mergeRuns h331776 h333824)))) (mergeRuns (mergeRuns (mergeRuns h335872 h337920) (mergeRuns h339968 (mergeRuns h342016 h344064))) (mergeRuns (mergeRuns h346112 h348160) (mergeRuns h350208 (mergeRuns h352256 h354304))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h356352 h358400) (mergeRuns h360448 h362496)) (mergeRuns (mergeRuns h364544 h366592) (mergeRuns h368640 (mergeRuns h370688 h372736)))) (mergeRuns (mergeRuns (mergeRuns h374784 h376832) (mergeRuns h378880 (mergeRuns h380928 h382976))) (mergeRuns (mergeRuns h385024 h387072) (mergeRuns h389120 (mergeRuns h391168 h393216)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h395264 h397312) (mergeRuns h399360 h401408)) (mergeRuns (mergeRuns h403456 h405504) (mergeRuns h407552 (mergeRuns h409600 h411648)))) (mergeRuns (mergeRuns (mergeRuns h413696 h415744) (mergeRuns h417792 (mergeRuns h419840 h421888))) (mergeRuns (mergeRuns h423936 h425984) (mergeRuns h428032 (mergeRuns h430080 h432128))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h434176 h436224) (mergeRuns h438272 (mergeRuns h440320 h442368))) (mergeRuns (mergeRuns h444416 h446464) (mergeRuns h448512 (mergeRuns h450560 h452608)))) (mergeRuns (mergeRuns (mergeRuns h454656 h456704) (mergeRuns h458752 (mergeRuns h460800 h462848))) (mergeRuns (mergeRuns h464896 h466944) (mergeRuns h468992 (mergeRuns h471040 h473088))))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h475136 h477184) (mergeRuns h479232 h481280)) (mergeRuns (mergeRuns h483328 h485376) (mergeRuns h487424 (mergeRuns h489472 h491520)))) (mergeRuns (mergeRuns (mergeRuns h493568 h495616) (mergeRuns h497664 (mergeRuns h499712 h501760))) (mergeRuns (mergeRuns h503808 h505856) (mergeRuns h507904 (mergeRuns h509952 h512000))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h514048 h516096) (mergeRuns h518144 h520192)) (mergeRuns (mergeRuns h522240 h524288) (mergeRuns h526336 (mergeRuns h528384 h530432)))) (mergeRuns (mergeRuns (mergeRuns h532480 h534528) (mergeRuns h536576 (mergeRuns h538624 h540672))) (mergeRuns (mergeRuns h542720 h544768) (mergeRuns h546816 (mergeRuns h548864 h550912)))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns (mergeRuns h552960 h555008) (mergeRuns h557056 h559104)) (mergeRuns (mergeRuns h561152 h563200) (mergeRuns h565248 (mergeRuns h567296 h569344)))) (mergeRuns (mergeRuns (mergeRuns h571392 h573440) (mergeRuns h575488 (mergeRuns h577536 h579584))) (mergeRuns (mergeRuns h581632 h583680) (mergeRuns h585728 (mergeRuns h587776 h589824))))) (mergeRuns (mergeRuns (mergeRuns (mergeRuns h591872 h593920) (mergeRuns h595968 (mergeRuns h598016 h600064))) (mergeRuns (mergeRuns h602112 h604160) (mergeRuns h606208 (mergeRuns h608256 h610304)))) (mergeRuns (mergeRuns (mergeRuns h612352 h614400) (mergeRuns h616448 (mergeRuns h618496 h620544))) (mergeRuns (mergeRuns h622592 h624640) (mergeRuns h626688 (mergeRuns h628225 h628226)))))))))
end A355269

/- Endpoints355 -/
namespace A355269

theorem initial_unused : usedHalf st0 = ∅ := by
  ext z
  by_cases h : z%3=0 <;>
    simp [usedHalf,st0,normalHalf,State.front,State.bits,usedPosition,halfIndex,h] <;> omega

theorem final_step : step st628225 = some st628226 := by
  have h := h628226
  cases he : step st628225 with
  | none => simp [run,he] at h
  | some t => simpa [run,he] using h

theorem last_square (z : Nat)
    (h : st628226.oddRoot = (if (2*z).sqrt*(2*z).sqrt=2*z then st628225.oddRoot else st628225.oddRoot+2)) :
    IsSquare (2*z) := by
  by_cases hs : (2*z).sqrt*(2*z).sqrt=2*z
  · exact ⟨(2*z).sqrt,hs.symm⟩
  · have diff : st628226.oddRoot ≠ st628225.oddRoot+2 := by decide +kernel
    exact False.elim (diff (by simpa [hs] using h))

end A355269

/- RunCore355 -/
namespace A355
open A355269

theorem run_mono {k : ℕ} {s t : State} (r : run k s=some t) :
    s.oddRoot ≤ t.oddRoot ∧ s.normalFront ≤ t.normalFront := by
  induction k generalizing s with
  | zero => simp [run] at r; subst t; exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    cases hst : step s with
    | none => simp [run,hst] at r
    | some v =>
      have rem : run k v=some t := by simpa [run,hst] using r
      obtain ⟨h1,h2⟩ := step_mono hst
      obtain ⟨g1,g2⟩ := ih rem
      exact ⟨h1.trans g1,h2.trans g2⟩

theorem run_closed (P : State → Prop)
    (single : ∀ s t, step s=some t → t.oddRoot ≤ 1255515 → s.normalFront ≤ 630000 → P s → P t)
    {k : ℕ} {s t : State} (r : run k s=some t) (start : P s)
    (oddCap : t.oddRoot ≤ 1255515) (frontCap : t.normalFront ≤ 630000) : P t := by
  induction k generalizing s with
  | zero => simp [run] at r; subst t; exact start
  | succ k ih =>
    cases hst : step s with
    | none => simp [run,hst] at r
    | some v =>
      have rem : run k v=some t := by simpa [run,hst] using r
      exact ih rem (single s v hst ((run_mono rem).1.trans oddCap) ((run_mono r).2.trans frontCap) start)

end A355

/- Run355 -/
namespace A355
open A355269

def Live (s : State) : Prop :=
  Rep s.oddRoot s.root (usedHalf s) ∧ 0 < s.normalFront ∧ 0 < s.thirdFront ∧ s.root ≤ 1255520

theorem run_live (cov : covers) (so : separated) (hyp : Hyp) {k : ℕ} {s t : State}
    (r : run k s=some t) (start : Live s) (oddCap : t.oddRoot ≤ 1255515)
    (frontCap : t.normalFront ≤ 630000) : Live t := by
  apply run_closed Live ?_ r start oddCap frontCap
  intro s v hst oc fc hstart
  obtain ⟨rep,fn,ft,rc⟩ := hstart
  obtain ⟨z,least,used,os,rs,fn',ft'⟩ := step_sound hst fn ft rep.2.1 rc
  exact ⟨advance_rep cov so hyp rep oc least used os rs,fn',ft',step_root_cap hst oc fc⟩

end A355

/- FinishShort -/
namespace A355
open OMA.S_oeis_a355269 A355269

theorem impossible (h : Hyp) (cov : covers) : False := by
  have so : separated := by
    intro s r i j hs hcap hr hlt hi hj
    by_cases small : s ≤ 65
    · exact small_separated hs hr small hlt hi hj
    · have odd := Nat.odd_iff.mp hs
      exact large_separated (by omega) hcap hs hr hlt h hi hj
  have start : Live st0 := by
    refine ⟨?_,by decide,by decide,by decide⟩
    rw [initial_unused]
    exact initial_rep cov so
  have live := run_live cov so h exactPrefix start (by decide) (by decide)
  obtain ⟨rep,fn,ft,rc⟩ := live
  obtain ⟨z,least,_,os,_,_,_⟩ := step_sound (s:=st628225) (t:=st628226) final_step fn ft rep.2.1 rc
  obtain ⟨_,_,i,hi,_,_,hU⟩ := rep
  exact terminal_impossible h hi hU (by decide : Even st628225.root) least (last_square z os)

theorem square_conjectures_fail : ¬ Hyp := fun h => impossible h (fun _ hm => covered hm)

end A355

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a355269.main) := by
  intro ⟨h1,h2,_,_⟩
  apply A355.square_conjectures_fail
  exact ⟨fun n h => h1 (n+1) (by omega) h,fun n h h' => h2 (n+1) (by omega) h h'⟩
