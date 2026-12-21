# Créditos de la cadena — autores por archivo (2026-12-13)

Fuente: líneas `Authors:` de cada `.lean` (literal). Donde el archivo no trae
header, autores por `git log` del archivo (marcado `GIT:`). Alcance: 10 drafts
joint + suppliers TauCeti (7 mergeados + 17 abiertos) + 59 archivos Physlib de
Eduardo + imports Mathlib nivel 1 + 3 roadmaps. Credenciales (PhD) NO
verificadas aquí: esto es autoría de archivos, completa y sin omisiones.

## 1. Joint drafts (10, `tauceti_wt_joint`, sin commit)

| Archivo | Autores header |
|---|---|
| Trigonometric/BitThreshold.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Trigonometric/SphereCurvature.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Trigonometric/CosmologicalConstantBits.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Trigonometric/LatticeTotalGap.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Relativity/Lorentzian/NRS3ACDMClosing.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| AdjMatrix/CubeModes.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Lorentzian/EinsteinCouplingFromBit.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Lorentzian/SoftCouplingPlanck.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| PartitionEntropy/LandauerBitBridge.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Matrix/DiracChain.lean | Eduardo Nava-Hernández, The Tau Ceti contributors |

## 2. TauCeti main tocado por la cadena (merged + edits + imports)

| Archivo | Autores header |
|---|---|
| InnerProductSpace/Gram/Pair.lean (#54096) | The Tau Ceti contributors |
| Combinatorics/Johnson.lean (#54314,#54337) | The Tau Ceti contributors |
| Combinatorics/Kneser.lean (#54314,#54337) | The Tau Ceti contributors |
| PathGraph/LapSpectrum.lean (#54314 + #59119) | Eduardo Nava-Hernández, The Tau Ceti contributors |
| StronglyRegular/Moore.lean (#54314,#54337) | The Tau Ceti contributors |
| Data/Finset/Card.lean (#54314,#54337) | The Tau Ceti contributors |
| PathGraph/AdjSpectrum.lean (#54337,#54850 + #59104) | Eduardo Nava-Hernández, The Tau Ceti contributors |
| InnerProductSpace/Complex.lean (#54659) | GIT: AxelDlv00, naype888-cloud, sqrt-of-2, tauceti-ai-for-science |
| LinearPMap/SelfAdjoint.lean (#54659) | The Tau Ceti contributors |
| LinearPMap/Uncertainty.lean (#54659) | Eduardo Nava-Hernandez, The Tau Ceti contributors |
| LinearPMap/Basic.lean (#54659) | The Tau Ceti contributors |
| AdditiveFunction.lean (#56332) | The Tau Ceti contributors |
| AdjMatrix/Basic.lean (#56332,#57069) | The Tau Ceti contributors |
| AdjMatrix/Copy.lean (#56332) | Eduardo Nava-Hernández, The Tau Ceti contributors |
| Copy.lean (#56332) | The Tau Ceti contributors |
| AdjMatrix/BipartiteSpectrum.lean (#57069 + #59117) | The Tau Ceti contributors (+Eduardo vía PRs) |
| Trigonometric/Sinc.lean (import + #59185) | The Tau Ceti contributors (+Eduardo vía PR #59185) |
| PartitionEntropy/Finite.lean (import) | The Tau Ceti contributors |
| Lie/GeneralLinear/BlockDiagonal.lean (#57802) | The Tau Ceti contributors (+Eduardo vía PR) |
| Analysis/Matrix/Kronecker.lean (#57802) | The Tau Ceti contributors (+Eduardo vía PR) |
| LinearAlgebra/Matrix/Kronecker/Basic.lean (#57802) | The Tau Ceti contributors (+Eduardo vía PR) |

## 3. PRs abiertos — archivos nuevos (header = Eduardo + colectivo)

GaussForce.lean (#59371), Uncertainty.lean QF (#59370), BinaryBits.lean (#59291),
Rindler.lean (#59107), SpectralGap.lean LA (#59105), BoxProd.lean (#57802),
StaggeredMass.lean (#55986), AttenuatedVecMulVec.lean (#55910),
LatticeUnifiedGap.lean + TightBindingCoherencePos.lean (#55909),
BoundaryBits.lean (#54406), HorizonBitEnergy.lean (#54405),
CoherenceConstant.lean (#54296), Unruh.lean (#54099).
Todos: `Authors: Eduardo Nava-Hernández, The Tau Ceti contributors`.

## 4. Mathlib nivel 1 (imports directos de los drafts)

| Archivo | Autores |
|---|---|
| Algebra/Order/Field/Basic | Robert Y. Lewis, Leonardo de Moura, Mario Carneiro, Floris van Doorn |
| Algebra/Order/Floor/Defs | Mario Carneiro, Kevin Kappelmann |
| Analysis/SpecialFunctions/Log/Basic | Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne |
| Trigonometric/Basic | Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson |
| Trigonometric/DerivHyp | Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson |
| LinearAlgebra/Matrix/Kronecker | Filippo A. E. Nuccio, Eric Wieser |
| LinearAlgebra/Matrix/Notation | Anne Baanen, Eric Wieser |
| LinearAlgebra/Matrix/Trace | Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen |
| Tactic/Abel | Mario Carneiro, Kim Morrison |
| Topology/Algebra/Order/Field | Benjamin Davidson, Devon Tuma, Eric Rodriguez, Oliver Nash |

## 5. Roadmaps (Suggested.lean, sin header → GIT, los 3 solo Eduardo)

TightBindingCoherenceConstant (#5259), TightBindingAlphaModel (#4632),
HorizonThermodynamicsAndUnruh (#4384). ⚠️ Sugeridos sin header formal.

## 6. Physlib — 59 archivos de los 54 PRs mergeados

Header `Eduardo Nava-Hernandez` solo (30): Bloch/TightBindingChain,
Crystal/Examples/{AxisStepWords,Monoclinic,Orthorhombic,Rhombohedral,
TetragonalHexagonal}, Crystal/InvariantStateUncertainty,
PointGroup/{Monoclinic,Orthorhombic,Rhombohedral,Sublattices,
TetragonalHexagonal}, TightBindingChain/{Cube/AxisCommutation,
Current/MandelstamTamm,Open/Basic,Open/LocalizedUncertainty,
VelocityBand/Basic,VelocityBand/Width}, ProbabilisticTheory/{HilbertSpace/
State/VectorUncertainty,StarAlgebra/{CovarianceForm,CovarianceFormUnitalMap,
StateUncertainty}}, QM/{HilbertSpaces/FiniteTarget/{Operators,Product,
ProductState}}, Relativity/{Fermions/Dirac/MinimalDimension,PauliMatrices/
Anticommuting}, Physlib/{CondensedMatter/Crystal/Bravais/Basic,
Relativity/SL2C/{CayleyKlein,Cover}}.

Co-autores en header: PointGroup/{Count,Cubic} → Tom Ole Diem;
ProbabilisticTheory/CStarAlgebra/Uncertainty → Tom Ole Diem, Eduardo
Nava-Hernandez; QM/Blackbody/RayleighJeans → Eduardo Nava-Hernandez,
Samyak Rai; TightBindingChain/Basic, SO3/Basic, SL2C/Basic →
Joseph Tooby-Smith (archivos suyos extendidos por Eduardo).

Sin header → autores por GIT: AlgebraicFramework/{CStarAlgebra/
Uncertainty,HilbertSpace/State/{DensityUncertainty,VectorUncertainty}} →
Eduardo + Tom Diem; TightBindingChain/{Cube,CurrentEigenstates,Current,
ElementalUncertainty,LongChainLimit,LongChainMonotonicity,MandelstamTamm,
MandelstamTammMaxCurrent,MaxCurrentState,MaxCurrentVariances,OpenBoundary,
Saturation,SpeedLimit,Uncertainty,VelocityBand,VelocityBandWidth,
VolumetricQuantum} → Eduardo + Joseph Tooby-Smith (Uncertainty.lean
también Tom Diem).

## 7. Raíces de import (vía GIT, solo líneas de import de Eduardo)

PhyslibAlpha.lean: Alex Vergara Gil, Andrea Palessandro, Bjørn Kjos-Hanssen,
brentius, Cameron Lee, Daniel Leonforte, dl-eigenart, Eduardo Nava Hernandez,
Elijah Cavan, hkjtsgmc79-boop, Joseph Tooby-Smith, juanjfndz, Mirco Milletarì,
nateabr, Philippe Emile Christian Kevorkian (/KEVORKIAN), Rithwik Ranganathan,
Robby Sneiderman, SabrinaPasterski, Tom Diem, Zhi Kai Pong.
Physlib.lean: aadarsh agarwal, Andrea Pari, Anna Mei, Anoddy, artmountain,
August, doxtor6, Emil Kuban, Florian Wiesner, Giuseppe Barbalinardo,
giuseppe.sorge, Gregory Loges, Hannah, Justin Findlay, kastch, Lazar Milikic,
LibertasSpZ, Luca Mantani, Matteo Cipollina, Mehardeep-Singh-GG, m.hirotaka,
Michal Mogielnicki (/Michał), Nicola Bernini, Nicolas Rouquette, Nikolai
Kashcheev, Pranav-Magdum, RAHUL PAMULA, RaunakChhatwal, Robert Forrest,
Scott Hughes, WahajAyub, Wouter Deconinck (+ los ya listados arriba que
repiten: Cameron Lee, dl-eigenart, Eduardo, hkjtsgmc79-boop, Joseph,
juanjfndz, nateabr, Kevorkian, Rithwik, Robby, Samyak Rai, Tom Diem,
Zhi Kai Pong).

## 8. Índice único (~81 nombres/cuentas + 1 colectivo)

Eduardo Nava-Hernández = Eduardo Nava Hernandez = naype888-cloud (una persona);
The Tau Ceti contributors (colectivo, desglosado abajo vía `git log` de los 21
archivos de §2); **cuentas reales de §2 TauCeti:** AxelDlv00, Robertboy18,
bjbraams, bwebste, dga471, jmamvanneerven, pimotte-agent, sflicht, sqrt-of-2,
theebayuser, weiwensangsang (y bots: mm3141-bot, tauceti-ai-for-science,
tauceti-redteam[bot]); Joseph Tooby-Smith; Tom Ole Diem = Tom Diem; Samyak Rai;
Robert Y. Lewis; Leonardo de Moura; Mario Carneiro; Floris van Doorn; Kevin
Kappelmann; Chris Hughes; Abhimanyu Pallavi Sudhir; Jean Lo; Calle Sönne;
Benjamin Davidson; Filippo A. E. Nuccio; Eric Wieser; Anne Baanen; Johannes
Hölzl; Patrick Massot; Casper Putz; Kim Morrison; Devon Tuma; Eric Rodriguez;
Oliver Nash; + §7.

## 9. Flags (antes de publicar/PRs)

- Los 10 drafts de `tauceti_wt_joint` ya traen header Apache-2.0 estándar (`Copyright (c) 2026 Eduardo Nava-Hernández` / `Authors: Eduardo Nava-Hernández, The Tau Ceti contributors`).
- 3 Suggested.lean sin header → solo Eduardo por git (agregar si se citan).
- ~22 archivos Physlib sin header → atribuidos por git (Eduardo+Joseph/Tom).
- `Physlib.lean`/`PhyslibAlpha.lean` solo aportan líneas de import (§7 aparte).
- `tauceti-ai-for-science`, `mm3141-bot` y `tauceti-redteam[bot]` son bots; no son personas.

