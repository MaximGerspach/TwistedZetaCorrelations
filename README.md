# TwistedZetaCorrelations
Lean Formalisation of the paper "Twisted Correlations of Zeta Zeros"

## What is here

- `LeanAI/TwistedCorrelations/Statement.lean`: Theorem 1.2 (`MainTheorem`), frozen.
- `LeanAI/TwistedCorrelations/Corollaries.lean`: Corollaries 1.3 and 1.4, frozen.
- `verify-statement.ps1`: checks both frozen files against their SHA-256 fingerprints
  (`Statement.sha256`, `Corollaries.sha256`).
- `LeanAI/TwistedCorrelations/Checks.lean`, `CorChecks.lean`: sanity checks of the statements.
- `LeanAI/TwistedCorrelations/Proof/`: the proofs. `Proof/BLUEPRINT.md` maps each result of the
  paper to its Lean name and lists every place where the formal proof departs from the paper.
- `LeanAI/TwistedCorrelations/RESEARCH.md`: what was already formalised elsewhere.
- `Zeta23/`: ported from Anthropic's formal-math (Apache-2.0); see `Zeta23/PORTED.md`,
  `Zeta23/LICENSE` and `Zeta23/NOTICE`.

## Status

`TwistedCorrelations.Proof.mainTheorem : MainTheorem` and
`TwistedCorrelations.Proof.corollaries : Corollaries` are proved with no `sorry`;
`#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`.
Lean v4.34.0-rc1, with Mathlib pinned in `lake-manifest.json`.

To check: `lake build`, then `powershell -ExecutionPolicy Bypass -File .\verify-statement.ps1`.

## Setup: Lean 4 + Mathlib, set up to work with Claude

### What this is

A ready-to-build Lean 4 project pinned against a specific Mathlib commit, plus
three PowerShell scripts that make the loop between you and Claude tight.

```
LeanAI/
├─ lakefile.toml        project config; Mathlib pinned by commit
├─ lean-toolchain       Lean version (v4.34.0-rc1)
├─ lake-manifest.json   exact revisions of Mathlib and its dependencies
├─ LeanAI.lean          root module — import each new file here
├─ LeanAI/
│  ├─ Basic.lean        smoke test: if this compiles, you're done
│  └─ Scratch.lean      your working file
├─ setup.ps1            one-time install
├─ check.ps1            build once → logs/build.log
├─ watch.ps1            rebuild on save → logs/build.log
└─ logs/                setup.log, build.log  ← Claude reads these
```

### One-time setup

Open PowerShell in this folder and run:

```powershell
powershell -ExecutionPolicy Bypass -File .\setup.ps1
```

It installs elan (the Lean toolchain manager), resolves Mathlib, downloads
Mathlib's **prebuilt** `.olean` cache, and builds. Budget 15–40 minutes and
about 10 GB of disk — nearly all of it the cache download. It never compiles
Mathlib from source; that would take hours.

Prerequisites it will try to handle, and complain clearly about if it can't:
Git for Windows, and VS Code with the `lean4` extension.

When it finishes, open this folder in VS Code and open `LeanAI\Basic.lean`.
The Infoview panel on the right shows the goal state at your cursor — that
panel is the whole reason to work locally rather than in a terminal.

### Daily workflow

Leave this running in a terminal:

```powershell
powershell -ExecutionPolicy Bypass -File .\watch.ps1
```

Now every time a `.lean` file changes, the project rebuilds and the full
compiler output lands in `logs/build.log`. Claude can read that file directly
from this folder, so the loop is:

1. You say what you want to prove.
2. Claude writes or edits a file in `LeanAI\`.
3. `watch.ps1` rebuilds; Claude reads `logs/build.log` and fixes what broke.
4. You watch it happen in VS Code's Infoview and steer.

No copy-pasting error messages. If you'd rather build on demand, use
`check.ps1` instead — same log, one shot.

### How the work splits

Claude keeps a full Mathlib source checkout in its sandbox, pinned to the exact
commit this project uses. That means it can grep for the real name and exact
signature of any lemma rather than guessing — which is where most Lean
iteration time normally goes. What it cannot do is run Mathlib itself; your
machine is the compiler. Hence `logs/build.log`.

Practically: Claude is good at finding the right lemmas, drafting proof
skeletons with `sorry` holes, and repairing error messages. You are good at
saying what's actually worth proving and noticing when a formalisation has
drifted from the mathematics you meant.

### Adding a file

Create `LeanAI\MyTopic.lean`, then add `import LeanAI.MyTopic` to
`LeanAI.lean` so `lake build` picks it up.

### Useful in-editor commands

```lean
#check Nat.succ_le_iff          -- show a lemma's statement
#print Finset.sum_range_succ    -- show its proof
example : 2 + 2 = 4 := by exact?    -- search for a closing proof term
example : 2 + 2 = 4 := by apply?    -- search for applicable lemmas
open Finset in #check @sum_range_succ
```

`sorry` leaves a hole and downgrades the error to a warning, so the rest of the
file still elaborates. Useful for building a proof top-down.

### Troubleshooting

**`lake exe cache get` fails or is very slow.** It pulls from Azure blob
storage; corporate VPNs and some ISPs throttle it. Rerun — it resumes.

**Red squiggles everywhere in VS Code but `check.ps1` says OK.** The extension
is still loading Mathlib's oleans; the first file open after a restart takes
30–60 seconds. Watch the status bar.

**"unknown identifier" for something you're sure exists.** Usually a missing
import. `import Mathlib` (no suffix) pulls in everything — slow to load but a
useful diagnostic.

**Anything else.** Run `check.ps1` and tell Claude to read `logs/setup.log` or
`logs/build.log`.
