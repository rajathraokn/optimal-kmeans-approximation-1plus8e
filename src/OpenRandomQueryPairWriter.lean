import Mathlib.Tactic
namespace KMeansLP

def writePairBits : List Bool → List Bool → List Bool × ℕ
  | [], t => (false :: t, 1)
  | b :: bs, t =>
    let r := writePairBits bs t
    (true :: b :: r.1, r.2 + 2)

/-- A counted writer for OpenAI's pairBits format, including its delimiter. The count is the number of new output bits prepended to the supplied suffix. -/
theorem random_query_pair_writer (w t : List Bool) :
    (writePairBits w t).1 = (w.flatMap (fun b => [true,b])) ++ [false] ++ t ∧
    (writePairBits w t).2 = 2*w.length+1 :=
  by
    induction w with
    | nil => exact ⟨rfl, rfl⟩
    | cons b bs ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · simp [writePairBits, h1]
      · show (writePairBits bs t).2 + 2 = 2 * (bs.length + 1) + 1
        omega
#print axioms random_query_pair_writer
end KMeansLP
