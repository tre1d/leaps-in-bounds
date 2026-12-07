module

public import LeapsInBounds.Proofs.BookRamsey611.BookRamsey611Upper

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

/-- Every graph on 35 vertices has a six-page book or its complement has an
eleven-page book. The statement uses only Mathlib's graph and finset definitions. -/
theorem book_ramsey_6_11_upper_35_attested :
    ∀ G : SimpleGraph (Fin 35),
      (∃ u v, G.Adj u v ∧
        ∃ s : Finset (Fin 35), s.card = 6 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, (Gᶜ).Adj u v ∧
        ∃ s : Finset (Fin 35), s.card = 11 ∧ ∀ w ∈ s, (Gᶜ).Adj u w ∧ (Gᶜ).Adj v w) :=
  book_ramsey_6_11_upper_35

end LeapsInBounds.Proofs.BookRamsey611
