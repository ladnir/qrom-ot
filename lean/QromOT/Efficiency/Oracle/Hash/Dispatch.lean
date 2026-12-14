import QromOT.Efficiency.Oracle.Hash.QueryAddress

/-! The raw-word dispatcher checks codec validity before evaluating a hash. -/

namespace QromOT.BatchOT.CertifiedHash
open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev Route := Bool × (ℕ × List Bool)
abbrev routeEncoding : Route ↪ List Bool := encProd encBool (encProd encNat encBits)

def routedEval {A : Type} (bank : A → List QueryData)
    (route : A × List Bool → Route)
    (encode : (A × List Bool) × List Bool → List Bool) (p : A × List Bool) :
    List Bool :=
  if (route p).1 then
    let word := route p |>.2
    let seed := (bank p.1).getD word.1 ((0, 0), ([], []))
    encode (p, queryEval (seed, word.2))
  else []

theorem polyTime_routedEval {A : Type} {enc : A ↪ List Bool}
    {bank : A → List QueryData} {route : A × List Bool → Route}
    {encode : (A × List Bool) × List Bool → List Bool}
    (hs : ComputableInPolyTime bank enc (encList queryEncoding))
    (hr : ComputableInPolyTime route (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime encode (encProd (encProd enc encBits) encBits) encBits) :
    ComputableInPolyTime (routedEval bank route encode) (encProd enc encBits) encBits := by
  have hi := hr.snd'.fst'
  have ha := hr.snd'.snd'
  have hseed := listGetD_binary (encA := queryEncoding) ((0, 0), ([], [])) (hs.comp (fst enc encBits)) hi
  have heval := polyTime_queryEval.comp (hseed.prod ha)
  exact ite' hr.fst' (he.comp (id'.prod heval)) (const [])

theorem exists_routedQuery {A : Type} {enc : A ↪ List Bool} {a b : A → ℕ}
    {bank : A → List QueryData} {route : A × List Bool → Route}
    {encode : (A × List Bool) × List Bool → List Bool}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hs : ComputableInPolyTime bank enc (encList queryEncoding))
    (hr : ComputableInPolyTime route (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime encode (encProd (encProd enc encBits) encBits) encBits) :
    Nonempty (Quantum.CleanXor.Family enc a b fun p x j =>
      (routedEval bank route encode (p, List.ofFn x)).getD j.val false) :=
  Quantum.CleanXor.exists_family_getD ha hb (polyTime_routedEval hs hr he)

theorem routedEval_invalid {A : Type} (bank : A → List QueryData)
    (route : A × List Bool → Route)
    (encode : (A × List Bool) × List Bool → List Bool) (p : A × List Bool)
    (h : (route p).1 = false) :
    routedEval bank route encode p = [] := by
  simp [routedEval, h]

end QromOT.BatchOT.CertifiedHash
