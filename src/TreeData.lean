import Subdivision

namespace KMeansCentered

private def digit (s : ByteArray) (i : ℕ) : Option ℕ := do
  let c := (← s[i]?).toNat
  guard (33 ≤ c && c < 97)
  return c-33

private def readTan (s : ByteArray) (i : ℕ) : Option (ℚ × ℕ) := do
  match (← s[i]?).toNat with
  | 90 => return (0,i+1)
  | 79 => return (1,i+1)
  | 86 =>
    let a ← digit s (i+1)
    let b ← digit s (i+2)
    let c ← digit s (i+3)
    let d ← digit s (i+4)
    return (((((a*64+b)*64+c)*64+d:ℕ):ℚ)/2097152,i+5)
  | _ => none

def readTree (s : ByteArray) : ℕ → ℕ → Option (Tree × ℕ)
  | 0,_ => none
  | depth+1,i => do
    let k := (← s[i]?).toNat
    if h : 65 ≤ k ∧ k < 69 then
      let (l,j) ← readTree s depth (i+1)
      let (r,j') ← readTree s depth j
      return (.split ⟨k-65,by omega⟩ l r,j')
    match k with
    | 88 => return (.exterior,i+1)
    | 84 => return (.tube,i+1)
    | 77 | 78 =>
      let (t,j) ← readTan s (i+1)
      let (t',j') ← readTan s j
      return (if k=77 then .centered t t' else .natural t t',j')
    | _ => none

def treeCheck (s : String) (e e' : Bool) (B : Region) : Bool :=
  match readTree s.toUTF8 64 0 with
  | some (t,n) => n == s.toUTF8.size && t.accept e e' B
  | none => false

theorem treeCheck_sound (s : String) (e e' : Bool) (B : Region) (ok : treeCheck s e e' B = true) :
    Certified B e e' := by
  unfold treeCheck at ok
  split at ok
  · simp only [Bool.and_eq_true] at ok
    exact accepted_tree _ _ _ _ ok.2
  · contradiction

end KMeansCentered
