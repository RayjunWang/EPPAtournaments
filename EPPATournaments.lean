import Definitions.Def_TournamentEPPA_Basics
import Mathlib.Data.Finite.Defs
import EPPATournaments.Solution
import EPPATournaments.Coherent

/-! # Extending partial automorphisms of finite tournaments -/

namespace TournamentEPPA

/-- A single finite induced extension realizes every partial automorphism of the input tournament. -/
theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e := by
  exact solution r hr

/-- A single assignment extends all partial automorphisms. When the first range
equals the second domain, the composite law holds on all of the extension. -/
theorem finite_tournament_coherent_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (C : Type) (_ : Finite C) (t : C → C → Prop) (j : A ↪ C)
      (Φ : ∀ (D E : Set A) (p : D ≃ E),
        (∀ x y, r x.val y.val ↔ r (p x).val (p y).val) → Equiv.Perm C),
      IsTournament t ∧
      (∀ a b, t (j a) (j b) ↔ r a b) ∧
      (∀ D E p hp x y, t (Φ D E p hp x) (Φ D E p hp y) ↔ t x y) ∧
      (∀ (D E : Set A) (p : D ≃ E) hp (x : D), Φ D E p hp (j x.val) = j (p x).val) ∧
      ∀ (D E F : Set A) (p : D ≃ E) (q : E ≃ F)
        (hp : ∀ x y, r x.val y.val ↔ r (p x).val (p y).val)
        (hq : ∀ x y, r x.val y.val ↔ r (q x).val (q y).val) (z : C),
        Φ D F (p.trans q) (fun x y => (hp x y).trans (hq (p x) (p y))) z =
          Φ E F q hq (Φ D E p hp z) := by
  obtain ⟨B,hB,s,e,hs,he,ext⟩ := finite_tournament_eppa r hr
  obtain ⟨t,ht,hd,φ,ha,hx,hm⟩ := Coherence.upgrade hr hs ext
  refine ⟨Coherence.Rows r → B, inferInstance, t,
    e.trans ⟨Coherence.diagonal r, Coherence.diagonal_inj r⟩,
    fun D E p hp => φ D E ⟨p,fun x y => (hp x y).symm⟩, ht,
    fun x y => (hd (e x) (e y)).trans (he x y), ?_, ?_, ?_⟩
  · exact fun D E p hp => ha D E ⟨p,fun x y => (hp x y).symm⟩
  · exact fun D E p hp => hx D E ⟨p,fun x y => (hp x y).symm⟩
  · intro D E F p q hp hq z
    exact DFunLike.congr_fun (hm D E F ⟨p,fun x y => (hp x y).symm⟩
      ⟨q,fun x y => (hq x y).symm⟩) z

end TournamentEPPA
