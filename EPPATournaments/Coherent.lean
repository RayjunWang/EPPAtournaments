import EPPATournaments.Solution

/-!
# Coherent EPPA for finite tournaments

The proof upgrades an arbitrary ordinary witness by an odd wreath product.
The main result in this file is `TournamentEPPA.Coherence.upgrade`.
The root module applies it to the ordinary theorem.
Function composition and group multiplication act from right to left.
-/

noncomputable section

namespace TournamentEPPA
namespace Coherence

open EPPA.Tournament
open EPPA (Wr)
open scoped Classical

variable {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
variable {D E F : Set A}

/-- The domain and the range are part of the data of a partial automorphism. -/
def Iso (r : A → A → Prop) (D E : Set A) :=
  {p : D ≃ E // ∀ x y, r (p x).val (p y).val ↔ r x.val y.val}

def Iso.id (r : A → A → Prop) (D : Set A) : Iso r D D :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

def Iso.inv (p : Iso r D E) : Iso r E D :=
  ⟨p.val.symm, fun x y => by simpa using (p.property (p.val.symm x) (p.val.symm y)).symm⟩

/-- First apply `p`, then `q`. The whole intermediate subset must match. -/
def Iso.thenIso (p : Iso r D E) (q : Iso r E F) : Iso r D F :=
  ⟨p.val.trans q.val, fun x y => (q.property (p.val x) (p.val y)).trans (p.property x y)⟩

/-- Equivalence classes of isomorphic induced subtournaments, including the empty one. -/
def sameType (r : A → A → Prop) : Setoid (Set A) where
  r D E := Nonempty (Iso r D E)
  iseqv := ⟨fun D => ⟨Iso.id r D⟩, fun ⟨p⟩ => ⟨p.inv⟩,
    fun ⟨p⟩ ⟨q⟩ => ⟨p.thenIso q⟩⟩

abbrev Kind (r : A → A → Prop) := Quotient (sameType r)

def kind (r : A → A → Prop) (D : Set A) : Kind r := Quotient.mk _ D

theorem same (p : Iso r D E) : kind r D = kind r E :=
  Quotient.sound (show Nonempty (Iso r D E) from ⟨p⟩)

/-- Choose one chart from each copy to the fixed representative of its kind. -/
def chart (k : Kind r) (h : kind r D = k) : Iso r D k.out :=
  Classical.choice (Quotient.exact (h.trans k.out_eq.symm) : Nonempty (Iso r D k.out))

abbrev LocalGroup (k : Kind r) := ↥(aut (onSet r k.out))
abbrev Rows (r : A → A → Prop) := (k : Kind r) → LocalGroup k

theorem rows_odd [Finite A] (hr : IsTournament r) : Odd (Nat.card (Rows r)) := by
  let _ := Fintype.ofFinite (Kind r)
  unfold Rows
  rw [Nat.card_pi]
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) (by decide)
    (fun k _ => odd_aut (onSet_tournament (toEPPA hr) k.out))

/-- Express an arrow in the coordinates of the representative. -/
def localPart (p : Iso r D E) (k : Kind r)
    (d : kind r D = k) (e : kind r E = k) : LocalGroup k :=
  let a := ((chart k d).inv.thenIso p).thenIso (chart k e)
  ⟨a.val, a.property⟩

theorem localPart_apply (p : Iso r D E) (k : Kind r)
    (d : kind r D = k) (e : kind r E = k) (x : k.out) :
    (localPart p k d e).val x =
      (chart k e).val (p.val ((chart k d).val.symm x)) := rfl

theorem localPart_mul (p : Iso r D E) (q : Iso r E F) (k : Kind r)
    (d : kind r D = k) (e : kind r E = k) (f : kind r F = k) :
    localPart (p.thenIso q) k d f = localPart q k e f * localPart p k d e := by
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro x
  change _ = (localPart q k e f).val ((localPart p k d e).val x)
  simp only [localPart_apply, Equiv.symm_apply_apply]
  rfl

/-- Put the local automorphism in its factor, with identity on all other factors. -/
def offset (p : Iso r D E) : Rows r :=
  Pi.mulSingle (M := fun k : Kind r => LocalGroup k) (kind r D)
    (localPart p _ rfl (same p).symm)

theorem offset_at (p : Iso r D E) (k : Kind r)
    (d : kind r D = k) (e : kind r E = k) :
    offset p = Pi.mulSingle (M := fun k : Kind r => LocalGroup k) k (localPart p k d e) := by
  subst k
  rfl

theorem offset_mul (p : Iso r D E) (q : Iso r E F) :
    offset (p.thenIso q) = offset q * offset p := by
  rw [offset_at (p.thenIso q) (kind r E) (same p) (same q).symm,
    offset_at q (kind r E) rfl (same q).symm,
    offset_at p (kind r E) (same p) rfl, localPart_mul p q _ _ rfl _, Pi.mulSingle_mul]

/-- The row indexed by `i` sends `D` to its representative and then applies
the local automorphism in the corresponding factor of `i`. -/
def rowAt (k : Kind r) (d : kind r D = k) (i : Rows r) (x : D) : A :=
  ((i k).val ((chart k d).val x)).val

def row (D : Set A) (i : Rows r) (x : D) : A := rowAt (kind r D) rfl i x

theorem row_eq (k : Kind r) (d : kind r D = k) (i : Rows r) (x : D) :
    row D i x = rowAt k d i x := by
  subst k
  rfl

theorem row_offset (p : Iso r D E) (i : Rows r) (x : D) :
    row D (i * offset p) x = row E i (p.val x) := by
  rw [row_eq (kind r E) (same p), row_eq (kind r E) (D := E) rfl,
    offset_at p (kind r E) (same p) rfl]
  unfold rowAt
  rw [Pi.mul_apply, Pi.mulSingle_eq_same]
  change ((i (kind r E)).val ((localPart p (kind r E) (same p) rfl).val
    ((chart (kind r E) (same p)).val x))).val = _
  rw [localPart_apply, Equiv.symm_apply_apply]

theorem row_inj (D : Set A) (i : Rows r) : Function.Injective (row D i) :=
  Subtype.val_injective.comp
    ((i (kind r D)).val.injective.comp (chart (kind r D) (D := D) rfl).val.injective)

theorem row_good (D : Set A) (i : Rows r) (x y : D) :
    r (row D i x) (row D i y) ↔ r x.val y.val :=
  ((i (kind r D)).property _ _).trans ((chart (kind r D) (D := D) rfl).property x y)

/-! An invariant tournament on the power. Unanimity fixes the diagonal copy of B. -/

abbrev Wreath (r : A → A → Prop) (s : B → B → Prop) := Wr (Rows r) ↥(aut s)

def diagonal (r : A → A → Prop) (b : B) : Rows r → B := fun _ => b

theorem diagonal_inj (r : A → A → Prop) : Function.Injective (diagonal (B := B) r) :=
  fun _ _ h => congrFun h 1

def unanimous (s : B → B → Prop) (x y : Rows r → B) : Prop := ∀ i, s (x i) (y i)

theorem unanimous_invariant (g : Wreath r s) (x y : Rows r → B) :
    unanimous s (g • x) (g • y) ↔ unanimous s x y := by
  have at_i (i : Rows r) : s ((g • x) i) ((g • y) i) ↔ s (x (i*g.base)) (y (i*g.base)) :=
    (g.atRow i).property _ _
  constructor
  · intro h i
    have t := (at_i (i*g.base⁻¹)).mp (h _)
    rwa [inv_mul_cancel_right] at t
  · intro h i
    exact (at_i i).mpr (h _)

/-- Oddness gives a fallback orientation on pairs without unanimous direction. -/
theorem power_tournament [Finite A] [Finite B] (hr : IsTournament r) (hs : IsTournament s) :
    ∃ t : (Rows r → B) → (Rows r → B) → Prop, IsTournament t ∧
      (∀ a b, t (diagonal r a) (diagonal r b) ↔ s a b) ∧
      ∀ (g : Wreath r s) x y, t (g • x) (g • y) ↔ t x y := by
  have ho := Wr.odd (rows_odd hr) (odd_aut (toEPPA hs))
  obtain ⟨u,hu,hg⟩ := invariant (B := Rows r → B) (Wreath r s) ho
  let t (x y : Rows r → B) := unanimous s x y ∨ (¬ unanimous s y x ∧ u x y)
  have hn {x y : Rows r → B} (h : unanimous s x y) : ¬ unanimous s y x :=
    fun h' => (toEPPA hs).asymm (h 1) (h' 1)
  refine ⟨t, ofEPPA ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x h
      exact h.elim (fun h => hs.1 _ (h 1)) (fun h => hu.irrefl _ h.2)
    · intro x y h h'
      rcases h with h | ⟨hn₁, hu₁⟩ <;> rcases h' with h' | ⟨hn₂, hu₂⟩
      · exact hn h h'
      · exact hn₂ h
      · exact hn₁ h'
      · exact hu.asymm hu₁ hu₂
    · intro x y hxy
      by_cases h : unanimous s x y
      · exact .inl (.inl h)
      by_cases h' : unanimous s y x
      · exact .inr (.inl h')
      exact (hu.total hxy).imp (fun a => .inr ⟨h',a⟩) (fun b => .inr ⟨h,b⟩)
  · intro a b
    refine ⟨?_, fun h => .inl (fun _ => h)⟩
    rintro (h | ⟨h,h'⟩)
    · exact h 1
    have hab : a ≠ b := by rintro rfl; exact hu.irrefl _ h'
    exact ((toEPPA hs).total hab).resolve_right (fun hba => h fun _ => hba)
  · intro g x y
    unfold t
    rw [unanimous_invariant, unanimous_invariant, hg]

/-! Upgrade from an arbitrary ordinary EPPA witness. -/

/-- All the row maps can be lifted independently. No compatibility is assumed. -/
theorem twists {e : A ↪ B} (ext : ExtendsAll r s e) :
    ∃ T : Set A → Wreath r s, ∀ (D : Set A) (x : D) (i : Rows r),
      (T D • diagonal r (e x.val)) i = e (row D i x) := by
  have lifts (D : Set A) (i : Rows r) :
      ∃ g : ↥(aut s), ∀ x : D, g.val (e x.val) = e (row D i x) := by
    obtain ⟨g,hg,ha⟩ := ext D ⟨row D i, row_inj D i⟩ (fun x y => (row_good D i x y).symm)
    exact ⟨⟨g,hg⟩,ha⟩
  choose t ht using lifts
  exact ⟨fun D => ⟨1, t D⟩, fun D x i => ht D i x⟩

def lift (T : Set A → Wreath r s) (p : Iso r D E) : Wreath r s :=
  (T E)⁻¹ * Wr.shift ↥(aut s) (offset p) * T D

theorem lift_mul (T : Set A → Wreath r s) (p : Iso r D E) (q : Iso r E F) :
    lift T (p.thenIso q) = lift T q * lift T p := by
  unfold lift
  rw [offset_mul, Wr.shift_mul]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem lift_extends {e : A ↪ B} {T : Set A → Wreath r s}
    (hT : ∀ (D : Set A) (x : D) (i : Rows r),
      (T D • diagonal r (e x.val)) i = e (row D i x))
    (p : Iso r D E) (x : D) :
    lift T p • diagonal r (e x.val) = diagonal r (e (p.val x).val) := by
  unfold lift
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  funext i
  rw [Wr.shift_act, hT, hT, row_offset]

/-- A single assignment for all domains and ranges, preserving composition
when the range of the first map is exactly the domain of the second. -/
def ExtendsCoherently {C : Type} (r : A → A → Prop) (t : C → C → Prop) (j : A ↪ C) : Prop :=
  ∃ Φ : ∀ D E : Set A, Iso r D E → Equiv.Perm C,
    (∀ D E p x y, t (Φ D E p x) (Φ D E p y) ↔ t x y) ∧
    (∀ D E (p : Iso r D E) (x : D), Φ D E p (j x.val) = j (p.val x).val) ∧
    ∀ D E F (p : Iso r D E) (q : Iso r E F),
      Φ D F (p.thenIso q) = Φ E F q * Φ D E p

/-- The upgrade uses one factor per isomorphism type of induced subtournament.
It retains the entire given ordinary witness on the diagonal. -/
theorem upgrade [Finite A] [Finite B] (hr : IsTournament r) (hs : IsTournament s)
    {e : A ↪ B} (ext : ExtendsAll r s e) :
    ∃ t : (Rows r → B) → (Rows r → B) → Prop, IsTournament t ∧
      (∀ a b, t (diagonal r a) (diagonal r b) ↔ s a b) ∧
      ExtendsCoherently r t (e.trans ⟨diagonal r, diagonal_inj r⟩) := by
  obtain ⟨t,ht,hd,hg⟩ := power_tournament hr hs
  obtain ⟨T,hT⟩ := twists ext
  let act := MulAction.toPermHom (Wreath r s) (Rows r → B)
  refine ⟨t,ht,hd, fun _ _ p => act (lift T p), fun _ _ p => hg (lift T p),
    fun _ _ p x => lift_extends hT p x, ?_⟩
  intro D E F p q
  exact (congrArg act (lift_mul T p q)).trans (map_mul act _ _)

end Coherence
end TournamentEPPA
end
