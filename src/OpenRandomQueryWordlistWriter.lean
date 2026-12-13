import OpenRandomQueryPairWriter
namespace KMeansLP

def writeQueryFields : List (List Bool) → List Bool × ℕ
  | [] => ([],0)
  | w :: ws =>
    let rest := writeQueryFields ws
    let field := writePairBits w rest.1
    (true :: field.1, rest.2 + field.2 + 1)

/-- The output agrees with OpenAI's WordList.cons / WordList.encode convention. The counter measures emitted bits over the whole supplied list of fields. -/
theorem random_query_wordlist_writer (ws : List (List Bool)) :
    (writeQueryFields ws).1 =
      ws.foldr (fun w t => true :: ((w.flatMap (fun b => [true,b])) ++ [false] ++ t)) [] ∧
    (writeQueryFields ws).2 = 2*(ws.map List.length).sum + 2*ws.length :=
  by
    induction ws with
    | nil => exact ⟨rfl, rfl⟩
    | cons w ws ih =>
      obtain ⟨h1, h2⟩ := ih
      have p := random_query_pair_writer w (writeQueryFields ws).1
      constructor
      · show true :: (writePairBits w (writeQueryFields ws).1).1 = _
        rw [p.1, h1, List.foldr_cons]
      · show (writeQueryFields ws).2 + (writePairBits w (writeQueryFields ws).1).2 + 1 = _
        rw [p.2, h2]
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
#print axioms random_query_wordlist_writer
end KMeansLP
