"""Emit the single-file coherent proof for the Prove2Me environment on stdout.

The server exposes the ordinary theorem's statement. Its proof's internal
lemmas are unavailable there, so include the elementary group-action tools
used by the upgrade. Give them a separate namespace so that the emitted
proof also checks locally with the full proved dependency.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
ordinary = (ROOT / "EPPATournaments/Solution.lean").read_text(encoding="utf-8")
coherent = (ROOT / "EPPATournaments/Coherent.lean").read_text(encoding="utf-8")
goals = (ROOT / "EPPATournaments.lean").read_text(encoding="utf-8")


def extract(source, start, stop):
    a = source.index(start)
    b = source.index(stop, a)
    return source[a:b].strip()


def helpers():
    yield "noncomputable section"
    yield "open Set\nnamespace EPPA"
    yield extract(ordinary, "structure IsTournament {A", "/-- The values of the permutation")
    yield extract(ordinary, "def onSet (r :", "structure Chart (r :")
    yield "end Tournament"
    yield extract(ordinary, "@[ext] structure Wr", "def loc (y :")
    yield "end Wr\nend EPPA"
    yield "namespace EPPA.Tournament\nvariable {A B Q : Type} {r : A → A → Prop}"
    yield extract(ordinary, "theorem no_swap [Group Q]", "theorem request_pair (hr")
    yield "end EPPA.Tournament"
    yield "namespace TournamentEPPA"
    yield extract(ordinary, "theorem toEPPA {A :", "end TournamentEPPA")
    yield "end TournamentEPPA\nend"
    yield coherent[coherent.index("noncomputable section"):].strip()


imports = """import Definitions.Def_TournamentEPPA_Basics
import Theorems.Thm_TournamentEPPA_finite_tournament_eppa
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Logic.Equiv.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Choose

/-! Coherent EPPA for tournaments, from the proved ordinary theorem.
The first section supplies finite odd-group actions and invariant orientations.
The construction and the composition law are in TournamentEPPA.Coherence. -/"""
body = re.sub(r"\bEPPA(?=\.| \(|$)", "CoherentBase", "\n\n".join(helpers()), flags=re.M)
body = body.replace("toEPPA", "toActionTournament").replace("ofEPPA", "ofActionTournament")
goal = extract(goals, "theorem finite_tournament_coherent_eppa", "end TournamentEPPA")
goal = goal.replace("theorem finite_tournament_coherent_eppa", "theorem solution", 1)
sys.stdout.buffer.write((imports + "\n\n" + body + "\n\nopen TournamentEPPA\n\n" +
                         goal + "\n").encode("utf-8"))
