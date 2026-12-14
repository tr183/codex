# Verification of releases 1 to 18

Release 2 adds one module, `Lex.AghionBolton`, verified once on one Mac; the other 118 modules are those of release 1, unchanged, and were not re-verified. Its record is in "Release 2". Release 3 adds fourteen modules, verified each once, on one of six Macs; the 119 modules of release 2 are unchanged and were not re-verified. Its record is in "Release 3". Release 4 adds four modules, verified each once, on one of six Macs; the 133 modules of release 3 are unchanged and were not re-verified. Its record is in "Release 4". Release 5 adds eight modules, verified each once, on one of six Macs; the 137 modules of release 4 are unchanged and were not re-verified. Its record is in "Release 5". Release 6 adds one module, `Lex.RankedRules`, verified once on one Mac; the 145 modules of release 5 are unchanged and were not re-verified for this release. Its record is in "Release 6". Release 7 changes comments only in `Lex.RankedRules`, verified once on one Mac; the other 145 modules are unchanged and were not re-verified for this release. Its record is in "Release 7". Release 8 adds twenty modules, verified each once, on one of six Macs; the 146 modules of release 7 are unchanged and were not re-verified for this release. Its record is in "Release 8". Release 9 adds seventy-four modules and changes the comments of 112, verified each once, on one of six Macs; the other 54 modules of release 8 are unchanged and were not re-verified for this release. Its record is in "Release 9". Release 10 adds three modules and changes the docstrings of two, verified each once, on one of six Macs; the other 238 modules of release 9 are unchanged and were not re-verified for this release. Its record is in "Release 10". Release 11 adds one module, `Lex.Application`, verified once on one Mac; the 243 modules of release 10 are unchanged and were not re-verified for this release. Its record is in "Release 11". Release 12 adds six modules, verified each once, on one of six Macs; the 244 modules of release 11 are unchanged and were not re-verified for this release. Its record is in "Release 12". Release 13 changes the core's order of preference, with 73 modules re-proved under it, and adds seven modules, verified each once, on one of six Macs; the other 177 modules of release 12 are unchanged and were not re-verified for this release. Its record is in "Release 13". Release 14 adds two modules, `Lex.RuleResidues` and `Lex.ModelPriors`, each verified on one Mac; the 257 modules of release 13 are unchanged and were not re-verified for this release. Its record is in "Release 14". Release 15 adds four modules, each verified on one Mac; the 259 modules of release 14 are unchanged. Its record is in "Release 15". Release 16 adds three modules, each verified on one Mac; the 263 modules of release 15 are unchanged. Its record is in "Release 16". Release 17 adds two modules, each verified on one Mac; the 266 modules of release 16 are unchanged. Its record is in "Release 17". Release 18 adds one module, verified on one Mac; the 268 modules of release 17 are unchanged. Its record is in "Release 18" at the end. Everything before "Release 2" is the record of release 1.

**Verdict (release 1): VERIFIED**

- What: the 118 modules of `Lex/` as released (git tree of `Lex/`: `46e32024d4a160462a66359c46acc215d4bebb7b`; the sha256 of each source is in `verify.json`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` as released.
- Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0) with the package commits of `lake-manifest.json`.
- When: 2026-12-11 23:04:22 PST to 2026-12-11 23:11:30 PST (7 min wall time), on 6 Macs: m11 (Apple M1 Max, 19 modules), m12 (Apple M1 Max, 18 modules), m21 (Apple M2 Ultra, 19 modules), m22 (Apple M2 Ultra, 23 modules), m41 (Apple M4 Pro, 20 modules), m42 (Apple M4 Pro, 19 modules).
- Each module was compiled and checked once, on one Mac only. A module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there.
- Per module: (i) scan of the source, comments removed, for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option debug`; (ii) compile with `lean`, failing on any error or `sorry`; (iii) axiom audit of every declaration of the module, by `collectAxioms` and by walking the module's own definitions, admitting only propext, Classical.choice, Quot.sound; (iv) kernel replay of the module with `leanchecker`; (v) sha256 of the outputs and of every dependency used.
- Per Mac, negative controls: a planted `sorry` (caught by the scan, the compile and the audit), a planted `axiom` (caught by the scan and the audit), and a clean control that must pass: m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Result: 118 modules, 28316 declarations (19900 theorem, 7093 def, 541 ctor, 391 inductive, 391 rec), axioms used: Classical.choice, Quot.sound, propext.

## Checks of the run

- the plan is valid: yes
- the run was not interrupted: yes
- each module checked exactly once, on its assigned Mac: yes
- every step passed for every module (scan, compile, audit, leanchecker, hashes): yes
- leanchecker replayed each module's own declarations only: yes
- every dependency .olean used has the sha256 its verifier recorded: yes
- the Lex imports recorded in each .olean equal those the schedule used: yes
- each Mac compiled the commit's own source: yes
- every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes
- negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes

## Modules

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.Basic | m22 | Apple M2 Ultra | PASS | PASS (25.5 s, 0 warnings) | PASS | PASS | 132 | 31 | `c00c991b0907c837aae4024b47a328c60e38c60193e43fa72433c249957224db` |
| Lex.Axioms | m22 | Apple M2 Ultra | PASS | PASS (15.1 s, 0 warnings) | PASS | PASS | 1799 | 1054 | `03bb7b79515f439e32741b6b6ea4b82e42c0eecbb331904ba5fbf43566b68f53` |
| Lex.Model | m22 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 128 | 105 | `4672b52d16b31ae338c6eb43b3cbf3ea7abbbf353d8ecdfaa49575ffe1532121` |
| Lex.Existence | m22 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 253 | 161 | `42f864771754d07e768b294f5ed9921e337f56d593516417c595c0d4cf435034` |
| Lex.Environment | m22 | Apple M2 Ultra | PASS | PASS (5.9 s, 0 warnings) | PASS | PASS | 483 | 365 | `cf45cf07c5d7bb6bff358d474635bd2922b95f77ee5a3fc4b339d49683ef910a` |
| Lex.EqualRights | m21 | Apple M2 Ultra | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 447 | 254 | `0e9180c2ae69ed10f179e2483c5a539980777d728729dd5eac043901c20901b3` |
| Lex.Freedom | m21 | Apple M2 Ultra | PASS | PASS (22.7 s, 0 warnings) | PASS | PASS | 300 | 183 | `c6b09ede4246a2a96960cede0fb9435ed17909980b03ad962866f6abf0eb35e6` |
| Lex.Checks | m41 | Apple M4 Pro | PASS | PASS (5.7 s, 0 warnings) | PASS | PASS | 307 | 212 | `f3cafa5a6af8411dca8c3a109ea9d85d8c12371cc1139e334ca726e367125d99` |
| Lex.Proportionality | m41 | Apple M4 Pro | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 408 | 323 | `5ce237f5ce879c6702cf67c8e4d367a245f771d6fa3e6bf2f004316f1d88ae28` |
| Lex.Concentration | m42 | Apple M4 Pro | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 244 | 179 | `a2020284e0fb1d84ae4167591ec56860f0ec93efcfd4ccf2a780875c53e1bd8c` |
| Lex.Markets | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 207 | 143 | `9896b9106022f0e33da3ddd0f7d2cacd64416680926eb403861a2b7305f1f15f` |
| Lex.Subsidiarity | m11 | Apple M1 Max | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 237 | 161 | `45122ade533d95077077001d64142be32efc7bf9aa44b55d490c3213a360be2e` |
| Lex.Suffering | m12 | Apple M1 Max | PASS | PASS (5.2 s, 0 warnings) | PASS | PASS | 283 | 219 | `d1bbad0cd6ddee100938505b659e9236e7ca21b385986b0e85a5d858e8b54b6e` |
| Lex.MarketFailures | m11 | Apple M1 Max | PASS | PASS (5.9 s, 0 warnings) | PASS | PASS | 294 | 242 | `056b45b104a24c150c61271c680eca85dfbbe5ed338182d408c8ee948ba1af0c` |
| Lex.DueProcess | m12 | Apple M1 Max | PASS | PASS (5.5 s, 0 warnings) | PASS | PASS | 408 | 265 | `73978c3371ab1da6af0092b3525867e4cc0fb94e5b4805b7e34e7babfc6c84ee` |
| Lex.Majority | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 290 | 241 | `1a74a5b7aaf932c659ff1aca0fe81cbdd35ac10a3c9b9ebec873c99ec5d5e886` |
| Lex.Arrow | m22 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 210 | 147 | `f6b2175d86bf47d9d8621737a0eff6c0e1d25194dbe190db28c7aeed93cd448c` |
| Lex.Supermajority | m42 | Apple M4 Pro | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 252 | 211 | `406b78446c3a0ee64daf8233f8e98db15c37fb396e0ee01280e8ca160076af63` |
| Lex.Accountability | m11 | Apple M1 Max | PASS | PASS (6.8 s, 0 warnings) | PASS | PASS | 444 | 315 | `9226b1264775a06f92245fb895c709bac2371ca882611d2dc1d12dc23526cf1e` |
| Lex.Representation | m21 | Apple M2 Ultra | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 443 | 306 | `fe714460ed42bef7c9b2a405ecd9ed23d38f996e180a0f16d3670963b50df3fc` |
| Lex.Catastrophe | m12 | Apple M1 Max | PASS | PASS (6.0 s, 0 warnings) | PASS | PASS | 338 | 239 | `c29e4663b547cee9f826132311af78bdfecf7f69855142421fb9ea8ee92fac21` |
| Lex.Courts | m41 | Apple M4 Pro | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 457 | 327 | `eb6ecd8241516d83c11a186940d4a258b48b463b8fcdd05d75e66346f03be8ef` |
| Lex.Torts | m22 | Apple M2 Ultra | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 252 | 197 | `d6308dd80008082200edc008acde7470632225f0f3f5291441e7faa68cbc2f70` |
| Lex.Derived | m12 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 415 | 401 | `1ed8ae199289f1157a897c55306dd266150583879b3ea0e4c91cb5d666d18918` |
| Lex.Speech | m21 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 204 | 124 | `00a9cab995e5004a6876e54aca3942a5b83489a698011b7f5dc651a30d88b155` |
| Lex.Contracts | m11 | Apple M1 Max | PASS | PASS (13.1 s, 0 warnings) | PASS | PASS | 440 | 249 | `4f23a6516bac93f238641894b0f460284a3dd87caae15b8700bb76c7e2cd7bbe` |
| Lex.IP | m42 | Apple M4 Pro | PASS | PASS (36.2 s, 0 warnings) | PASS | PASS | 434 | 322 | `a2b658ab24833875c8821d0b88e5fc2b6f29219f560c297daa2f21dfcd4b4a90` |
| Lex.Corporations | m12 | Apple M1 Max | PASS | PASS (6.7 s, 0 warnings) | PASS | PASS | 283 | 203 | `564855c87ca831f685c334dd9b6300e45ae792a17c14b06d041991ec1d4a9ac6` |
| Lex.Criminal | m22 | Apple M2 Ultra | PASS | PASS (5.2 s, 0 warnings) | PASS | PASS | 324 | 211 | `a68d9ff9e5a49efe3f0257de3e950de174d85c9acf7894733ce12620d6735c9b` |
| Lex.WeightedVoting | m41 | Apple M4 Pro | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 341 | 236 | `b74279d2ed0977a6b1e886b5842e5b19032c7c128e973257f88922f3b26cb70a` |
| Lex.Property | m21 | Apple M2 Ultra | PASS | PASS (6.3 s, 0 warnings) | PASS | PASS | 304 | 205 | `5e923ad45a2b2d9a4361bc9cf839cab34e97a665c2c3bb3f38a2aac40931d001` |
| Lex.Tax | m11 | Apple M1 Max | PASS | PASS (16.2 s, 0 warnings) | PASS | PASS | 412 | 298 | `680e7fd866fffcb613b8aef437d2c38193207186db00eca29c20083abb039f97` |
| Lex.Finance | m12 | Apple M1 Max | PASS | PASS (7.5 s, 0 warnings) | PASS | PASS | 517 | 315 | `fc9a620f627820181cf80b6d213c107e945ccf3dcb7e874f8ae51fd88438b66a` |
| Lex.International | m41 | Apple M4 Pro | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 367 | 240 | `34c89daad180c942cd0fce18598355fb864fa0df6655a0feb67fe89e75900895` |
| Lex.Bottlenecks | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 220 | 188 | `cf60fcf26445e285cd69cc8d28a73d6b4bf5e736fd17db45c8bb34dd27f2e084` |
| Lex.WeightedSupermajority | m22 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 208 | 162 | `9ddf739a4cd8424cb01afa00fbea52428de9b40a157039fe292d20e0ca73a05f` |
| Lex.Joint | m21 | Apple M2 Ultra | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 398 | 335 | `91100bfd361a9a9af72081703d13bd99bb9ae33d61c8bddffb13a7e7d5ee3735` |
| Lex.Worlds | m22 | Apple M2 Ultra | PASS | PASS (9.1 s, 0 warnings) | PASS | PASS | 751 | 661 | `a1cf7a202cfe0be76109ff0617e9cef2a8db527389a2826dc6d0949c0b9079d7` |
| Lex.LongRun | m11 | Apple M1 Max | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 199 | 152 | `27c68523a2e297048202874a02cb69dc9e26797c869af47ad25bee9cdde69271` |
| Lex.Simplicity | m41 | Apple M4 Pro | PASS | PASS (6.3 s, 0 warnings) | PASS | PASS | 501 | 321 | `73c26f47614e4ed6979f2cd3ff53435f8c936f756a881481f5ddc4010b8d4999` |
| Lex.Lineages | m22 | Apple M2 Ultra | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 220 | 179 | `136e7b9a041064b83eaa6d32e39990f22bcb352fb735cd49bb4cf5c6855276d8` |
| Lex.Evidence | m21 | Apple M2 Ultra | PASS | PASS (10.7 s, 0 warnings) | PASS | PASS | 377 | 268 | `27c11ade33249347dad8db5330702e1be79a382c91bf192cfd7d39258176c7ba` |
| Lex.CriminalGeneral | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 352 | 210 | `5fd2439e425eb10b65d70fd755bec4fbbd21a041b371b012e9563cfea3f1314a` |
| Lex.Family | m11 | Apple M1 Max | PASS | PASS (6.1 s, 0 warnings) | PASS | PASS | 246 | 138 | `70d6e5a1a6d07e115cc8fe7d8e4242e3d3112f6fae4297105b171d4ad7a6c2c2` |
| Lex.Insolvency | m12 | Apple M1 Max | PASS | PASS (4.6 s, 0 warnings) | PASS | PASS | 228 | 172 | `9fe8147ceb37cdab0f4b481bb68cf6b6ec9187467f6ecfae30263390566727b8` |
| Lex.ThreeActors | m41 | Apple M4 Pro | PASS | PASS (7.3 s, 0 warnings) | PASS | PASS | 436 | 364 | `31326c22b3f6a169b3447af78d9b0cab143a9e95c1522119fc8dc8e70dad99da` |
| Lex.Organs | m22 | Apple M2 Ultra | PASS | PASS (5.5 s, 0 warnings) | PASS | PASS | 395 | 239 | `775df8e4db12365ca0787a8a9a414124a8513c84229b354b2e5c6b614102c46f` |
| Lex.Insurance | m12 | Apple M1 Max | PASS | PASS (6.0 s, 0 warnings) | PASS | PASS | 280 | 144 | `24cb49587c2f07d6e15865893a30660ed71b61726a5b4ac22559195a2b261e63` |
| Lex.PersonalRights | m41 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 203 | 140 | `8ce37beff16d5ca1c1bb650287afde2918817300118fbef10fa6798d73c07c7f` |
| Lex.CriminalProcedure | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 198 | 160 | `665024dcd8d61729f0a440ef023cc3b2d97d07f5d0f745d58ea9cc111b012719` |
| Lex.Litigation | m11 | Apple M1 Max | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 252 | 175 | `0fbacfbd992ab1c433d8749c6a337dd58b12462122131bae3539349c513e587c` |
| Lex.Sanctions | m21 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 228 | 158 | `18d0c6430b7d3ae1f4e9b8bf050d87be0647077e3871fca6a188a24eadbd0bd0` |
| Lex.Defences | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 120 | 93 | `f59a921d95cd9dac68f2404d4c4a8ebcd539086b239cb6260a28a1031b05fb52` |
| Lex.CostBenefit | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 155 | 117 | `6dc07c42b1fe8e2d46485b48b8a4cc83883305998d00821c6a0f442913f6e47e` |
| Lex.DoubleDistortion | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 96 | 53 | `56a981823e1a0a60862412d182083c36ac2d685b46099f881203dba13e1f82ab` |
| Lex.Animals | m22 | Apple M2 Ultra | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 134 | 102 | `4e480f12386c57948aa161c26e04752bfab048a6a64d1b1da2332a46e30f99de` |
| Lex.SpecialPart | m21 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 179 | 133 | `3c8f9fc6ff367890581243bb83a5f28048941e59d132bf1c7d0dd1f21fbc0455` |
| Lex.Employment | m12 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 304 | 144 | `08a041f972cad494830834c46fef07b5868c0e8f6815e168ab9740f5c098306e` |
| Lex.Elections | m11 | Apple M1 Max | PASS | PASS (6.6 s, 0 warnings) | PASS | PASS | 420 | 289 | `f6afe7551f2c301d1f2c5c7b2ab65fd696f0ee2cb7c02f1f88f69eef76f3cbfb` |
| Lex.Standing | m22 | Apple M2 Ultra | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 293 | 183 | `2efd16602d507d6d91b8a0fd0063c1446e451b485cc42be287408eb1e18549be` |
| Lex.SocialInsurance | m12 | Apple M1 Max | PASS | PASS (7.0 s, 0 warnings) | PASS | PASS | 416 | 203 | `d7cb124ee8db3fbfeae45b38da8fbffeaa19a0ae6bb8f0f01e4828ab1941df01` |
| Lex.ContractsII | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 183 | 120 | `e318272512234d468d2e3f1e30f0c774e38f4517ee83cece3744bba645eed8b8` |
| Lex.Policing | m21 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 113 | 95 | `612b4573bf91af6b804fae72861ac4d7801a5af83c85625034afd57c3813f10a` |
| Lex.PublicDebt | m11 | Apple M1 Max | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 234 | 167 | `968080922cccc2f1bd22219f49f698eb84f5fa86986fb4cf634c3981a9314196` |
| Lex.TaxBases | m41 | Apple M4 Pro | PASS | PASS (7.7 s, 0 warnings) | PASS | PASS | 257 | 209 | `d8924afb10c8022f47e7b52db8429deaac97530079ccece0eb5ea0fb199a52bb` |
| Lex.Antitrust | m21 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 162 | 136 | `13367a2f56a2692c76edd2ffa39c7c2824c4960f213595bfbd77ff6678359597` |
| Lex.HumanRights | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 129 | 86 | `8d9b1f267beae0bd0d9a005f8043c9a0484eb3e1cee95d2006c6f6b7eb32361a` |
| Lex.AIGovernance | m12 | Apple M1 Max | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 200 | 176 | `a7fcfa86c405b5bffe0eab8581e9a4cb8dca356fc3ba7dc9fcb9e1d40b642d0c` |
| Lex.Cyberspace | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 220 | 138 | `248f93e283893abe8ceec209d77d63d01bf248ccabe0b4caf1cf6d4be28bb379` |
| Lex.Space | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 277 | 210 | `2c1c59cee1e02176f31275cbb2154df6c37e5ff93b65d10d20fa8824046f124e` |
| Lex.Treaties | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 156 | 121 | `c455eddb808957595c54907172cbe0e3b4915b573832a321a2665e65561c811b` |
| Lex.Administration | m21 | Apple M2 Ultra | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 178 | 151 | `c4a2e43d66f28c2c8d1d44f1045ce7e188954638454aecce0fc43f0a5c4040d3` |
| Lex.Peace | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 85 | 77 | `a0f95592f552acd41d5abd3a2c0c3742b8a27ee832db8a5ed13950be749b1e7f` |
| Lex.WarLaw | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 94 | 78 | `6aace702845609c36d30531328d26f7638dff78bcf5ca464f3244276436f3860` |
| Lex.PropertyII | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 142 | 109 | `9885c97376f99c12c4e50b4015a699d6c8822575cbdf1db08e357e2943c09c9c` |
| Lex.Health | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 183 | 91 | `8b5424f78f27b959f842502a47e37c8169b32e76ddb442c36439c774f97005a1` |
| Lex.TortsII | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 121 | 90 | `937a7c4dc45d3c99dd01b8a7633d2ceff11322eda669089ece9ff65bc6940e55` |
| Lex.ThreeActorsII | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 302 | 234 | `b1ba71f90afadae2a269ef97558089975f0cdccf7511a6f72b50c5c148f67863` |
| Lex.Securities | m12 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 206 | 127 | `e0f05e9787fd8d423e066b9de40ffc45aaa0f3216b334eb2e6f1409c1eb808f7` |
| Lex.Polities | m42 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 234 | 193 | `3cd3402e2b15d948fd47aaa5863486ad59ea6bdbe97c11137144f2ad473f7b6f` |
| Lex.Adjudication | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 114 | 107 | `6ee01ae3579f5028e8e72ecb3229870a66de053802eead0b035ca1d429eba578` |
| Lex.Obligations | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 149 | 101 | `a38702df19f5f562fd8dbc1b47b2749d6d8d23b2ddf4a2dd77b159734b35d1da` |
| Lex.TaxAdmin | m11 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 93 | 76 | `38d7bca8420e16ea8bd3b699956547cc2ca67399a939a090d8bcea0e4be9ab0b` |
| Lex.TradeII | m21 | Apple M2 Ultra | PASS | PASS (5.2 s, 0 warnings) | PASS | PASS | 154 | 106 | `e7086da0d89d41badb25c7265fc4c9bed65cc21c1750bab7a7e7b7ec0a8831b5` |
| Lex.TaxInternational | m42 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 98 | 78 | `c327d7f84eb26c06aaf870a1635b1efd438eb2b7a063a636b895f5652ee7b7c5` |
| Lex.GlobalGoods | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 205 | 100 | `640a59b06cf930ee04dbf1d384995f42c62ca7596eecd09e08558cece68480ce` |
| Lex.IPII | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 183 | 122 | `91e96ce25939849a4c51489dac262ccd9f16a8221f7db854ec1734428a4529a3` |
| Lex.CorporationsII | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 117 | 95 | `54c29bb8bf361cbf3691338fb8c6d6335e30d10358644e85e2911b25b691a77b` |
| Lex.ConflictOfLaws | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 62 | 57 | `fc9dfa702d26114cd719d96470c4959129a0caab5fbd86370425f7b9bf8ca307` |
| Lex.Succession | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 102 | 75 | `5783090c8eb1a530a3b0f1fa0ae49b7b5f1bda790772c5f9cc34c8bcde196e8a` |
| Lex.Transitions | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 103 | 84 | `0643928cb0feddfc90dfbd0f3c644383ec147b7cf3bfa1432896d118664c54d4` |
| Lex.Utilities | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 92 | 77 | `62a36ea1d7a5c9b138ef010198cb1dc45db66e952a15835881f9c18403aa0490` |
| Lex.Defence | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 84 | 68 | `3393284eaa387a3008ee9ed37e5825952c3220d90d6f97dd9a9087a19d4af9ae` |
| Lex.Education | m12 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 255 | 107 | `b03b356cc1dbd629e541a1621f04586c3af7ffe82395d8e4fa27d7cacad1c8db` |
| Lex.Population | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 215 | 142 | `90d379d0ddf14b2d14bd60e042704bf6a8e5f119fd9ce81c9aab64cabd7b1067` |
| Lex.BasicIncome | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 121 | 99 | `93198174966dfbdd0ddd7416968a46bfad2f1ee9dc47d52bc7fce832868a72b1` |
| Lex.Interpretation | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 54 | 51 | `e8281be68925b33d8a95a518800e0f901bdeb556fba13bac90196a8065890eac` |
| Lex.CommercialFinance | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 97 | 79 | `12cdc56a6c082390d59ebcc9d327b2a7553f4e1b213cda9accea886b9c19c446` |
| Lex.Regulation | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 72 | 62 | `ef1052f98151548b02376cc1c36c239dc7800dabef9e67f97a4bd136ce94ad46` |
| Lex.Profession | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 87 | 57 | `2545cde4694f548ad63796097f5f2df9378aa10522b1fe00fe814f879d57b01c` |
| Lex.FederalCourts | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 64 | 55 | `4066e9acdc8723477d13bc0f89ac7591a32ccd9cdf1eb66b549ab33c1f0d1603` |
| Lex.EqualityII | m11 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 226 | 93 | `a03342463a7a0e6b893044fc87f629f321e1e5d126b4cbc57e769ba868501c33` |
| Lex.Remedies | m22 | Apple M2 Ultra | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 100 | 71 | `a2685bf583d24c362d52e64192b4727d193e7b96792f67f07afda09d7e525bb0` |
| Lex.Intermediaries | m21 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 114 | 92 | `19679e7673811d3c21a4ed1d1385220bb1d8daa41f36be94833d691f6d144873` |
| Lex.CorporationsIII | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 76 | 65 | `a2d662c2b0346d5694051aa677c93936bee3326437cd98b13bf2475fb44421a5` |
| Lex.NationalSecurity | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 49 | 44 | `b684ad3e7b7a4e20184dec2a714eea8bb34dbaecf0de7786881a2f2ea61cbcd1` |
| Lex.SecuritiesII | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 134 | 114 | `73d48ca14dc3a0a3febe0edf15a9ce034b548be0d6fa0307e703bd1a3de53ed0` |
| Lex.Immigration | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 67 | 54 | `425d423c9d90e7353b1e12e3bac36af7474afd7cec3ecceb1cc0c02200c74810` |
| Lex.Transport | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 115 | 52 | `9b9c8a3e2992f2e992762e0458508ecbcb3db62d544a4f466c58497aaffd1c15` |
| Lex.Rectification | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 132 | 94 | `e139b4650aaae8077b1f14916a5b2009529835918c9ebdaccef5c16ce547a71f` |
| Lex.OrgansII | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 51 | 44 | `8fba1867ddf94856bbe33eb3311a2f3a8f8418b97e2ca596b891515fc85c4155` |
| Lex.Associations | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 159 | 86 | `7fdc27f009064f9c266e1bb41cc78a498981b7badff031795ac87ac216c1ac0a` |
| Lex.Resources | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 103 | 87 | `3dd990f5fdabced9940ee53113edc704566f487ad3ecdd041cb4beddd90a1f7d` |
| Lex.TaxFinance | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 99 | 91 | `a976be0e3421fb2f736a716b3443f2abcaed6b876f794fe4e592bfd7fe45d991` |
| Lex.CulturalProperty | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 51 | 39 | `5fca8e88b3ac826fd3c33907e70611148c86578b057aa845b6e4bf27f311ff8e` |
| Lex.EducationII | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 66 | 52 | `9fb5ad9f79dfd9ff7c7fc0323b55dcc645ae523a048b1baddd6dfca10aa4ea07` |
| Lex.BenchmarkGaps | m21 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 170 | 132 | `609c8b6c0a5fc930e7375598227e5dc0958e05f24027f072253b08aaf8d74d1c` |
| Lex.BenchmarkGapsII | m42 | Apple M4 Pro | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 141 | 117 | `2eaea035442d85eaeb58d23917221de315d4546800323d1274eae08fcadd1bf0` |

## scripts/verify.sh on one Mac

`scripts/verify.sh` was also run end to end on m42 (Apple M4 Pro) with `MATHLIB_PATH` set to a local mathlib v4.36.0 and 8 threads, from 2026-12-11 23:12:13 PST to 2026-12-11 23:36:11 PST (24 min), on a clone of this repository taken before this section and the time in README.md were added (the same files otherwise; `Lex/` tree `46e32024d4a160462a66359c46acc215d4bebb7b`). It repeats the fleet run on one machine, to show that the script works; its audit counts the same 28316 declarations and 19900 theorems. Its summary:

```
== Summary (2026-12-12 07:36 UTC, 23 min)
  toolchain                      PASS (Lean 4.36.0)
  files match SHA256SUMS         PASS (134 files)
  source checks                  PASS (5 checks)
  mathlib                        PASS (up to date (local checkout), nothing of it rebuilt)
  build                          PASS (118 modules; 0 Lean warnings, reported, not failing)
  axiom audit                    PASS (standard axioms only; the control is flagged)
  kernel replay                  PASS (leanchecker, 118 modules, one per call)
VERIFIED: every step passed.
```

## Earlier verifications of the same proofs

The release's Lean code is that of the development commits below, which were verified the same way, each module once on one Mac. The release changes comments and docstrings only: with comments and docstrings removed, every file of `Lex/` is identical to its counterpart at the last of them.

| Development commit | Contents | Verdict | Modules | Run | Macs |
|---|---|---|---|---|---|
| `f1e0869023f6` | the core and the first 116 modules | VERIFIED | 116 | 2026-12-11 14:27:52 PST to 14:34:44 PST | m11, m12, m21, m22, m41, m42 |
| `ebd82de02835` | with Lex.BenchmarkGaps (117 modules) | VERIFIED | 117 | 2026-12-11 16:33:23 PST to 16:40:59 PST | m11, m12, m21, m22, m41, m42 |
| `c66d0b0be6b2` | with Lex.BenchmarkGapsII (118 modules) | VERIFIED | 118 | 2026-12-11 17:21:09 PST to 17:28:18 PST | m11, m12, m21, m22, m41, m42 |

## Release 2

**Verdict: VERIFIED**

- What: `Lex/AghionBolton.lean` (sha256 `81438b7c61345d9ba96afa74a71e8c11d65dcfb53349e9368eaa853305c0f3b9`), which imports only mathlib and `Lex.Basic`. Git tree of `Lex/` in release 2: `16ad5cc6d65b251d07d9a005afa5d304a3abc57b`.
- The other 118 modules: unchanged from release 1. Comparing the git trees of `Lex/` (release 1 `46e32024d4a160462a66359c46acc215d4bebb7b`, release 2 `16ad5cc6d65b251d07d9a005afa5d304a3abc57b`), the only difference is the added `AghionBolton.lean`; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. They were not re-verified: each module is verified once, on one Mac, and their record above stands.
- Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Where and when: m41 (Apple M4 Pro), 2026-12-11 23:22:25 PST to 23:22:36 PST, one run, in a fresh build directory. `Lex.Basic` was compiled fresh in the same run from a development copy whose code (comments and docstrings removed) is identical to the released `Lex/Basic.lean`; compiled, it holds the same 132 declarations (31 theorems) as in release 1.
- Scan: `scripts/check_sources.py` on the release 2 tree (119 modules, comments removed, for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option debug`; the scanner's controls caught): PASS.
- Compile: `lean`, rc 0, 4 s, no messages (no error, warning or `sorry`).
- Axiom audit: rc 0, 3 s. Every constant in namespace `Lex.AghionBolton`, by `collectAxioms`: 247 declarations; axioms used: propext, Classical.choice, Quot.sound; declarations using any other: 0. `#print axioms` on the 37 main theorems: `[propext, Classical.choice, Quot.sound]` each. `audit/Audit.lean` now imports the module, so `scripts/verify.sh` audits it with the release's procedure.
- Kernel replay: `leanchecker --verbose Lex.AghionBolton`, rc 0, 2 s, replaying `Lex.AghionBolton` only.
- Negative controls: none were run anew for this module; those of m41 (a planted `sorry` and a planted `axiom` caught, a clean control passed) are in the release 1 record above.
- Declarations: 247 (165 theorem, 70 def, 6 ctor, 3 inductive, 3 rec), the constants the module's .olean lists, counted as `audit/Audit.lean` counts them (measured afterwards on the same Mac from the same .olean; all 247 are in namespace `Lex.AghionBolton`).
- Outputs: `.olean` sha256 `012e65df907729634d8e8ca1fdf8615a85fa07fa8893f3187ed0135a85b650c0`, `.ilean` sha256 `e9b674467af381ed872ae5c0ccdd6a5d47ca8dd19334978bee73d05924bf02fc`.
- Release 2 in all: 119 modules, 28563 declarations (20065 theorem, 7163 def, 547 ctor, 394 inductive, 394 rec): release 1's totals plus this module's.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.AghionBolton | m41 | Apple M4 Pro | PASS | PASS (4 s, 0 warnings) | PASS | PASS | 247 | 165 | `012e65df907729634d8e8ca1fdf8615a85fa07fa8893f3187ed0135a85b650c0` |

## Release 3

**Verdict: VERIFIED**

- What: 14 added modules, `Lex.RegulationMenu`, `Lex.CorrelatedBenches`, `Lex.AppealsOscillating`, `Lex.BequestJoint`, `Lex.WithinRules`, `Lex.HumansOnly`, `Lex.ForceDefence`, `Lex.ChecksOrder`, `Lex.QuickWins`, `Lex.CoreInstances`, `Lex.ConstPremises`, `Lex.StandardsBurdens`, `Lex.TermsEmergencies`, `Lex.VotingMath` (the sha256 of each source is in `verify.json`, under `release_3`). Git tree of `Lex/` in release 3: `0917db4bd4881006aac630ad458ac7c8787038e9`.
- The other 119 modules: unchanged from release 2. Comparing the git trees of `Lex/` (release 2 `16ad5cc6d65b251d07d9a005afa5d304a3abc57b`, release 3 `0917db4bd4881006aac630ad458ac7c8787038e9`), the only differences are the 14 added files; every other blob is identical, as are `lake-manifest.json` and `lean-toolchain`. `lakefile.toml` changes in its `description` only. The 119 were not re-verified: each module is verified once, and their records above stand.
- Where they come from: each added file is byte for byte the file of development commit `aa976607a2d0422871391cf5801177485777e17b` (same sha256 and git blob as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 132 modules: the 14 and the 118 of release 1 in their development form, which, with comments and docstrings removed, are identical to the released files (`Lex.AghionBolton` is not part of it).
- The run: the whole commit, all 132 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). 2026-12-12 04:43:45 PST to 2026-12-12 04:51:55 PST (8 min wall time), on 6 Macs: m11 (Apple M1 Max, 21 modules), m12 (Apple M1 Max, 20 modules), m21 (Apple M2 Ultra, 21 modules), m22 (Apple M2 Ultra, 25 modules), m41 (Apple M4 Pro, 23 modules), m42 (Apple M4 Pro, 22 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 14 modules: propext, Classical.choice, Quot.sound; no other.
- The same run counted, for the 118 modules of release 1 in their development form, 28316 declarations (19900 theorems), as release 1's record does.
- Scan of the release 3 tree with `scripts/check_sources.py` (133 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 133): PASS. `audit/Audit.lean` now imports the 14 modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations of the 14: 1427 (1029 theorem, 353 def, 15 ctor, 15 inductive, 15 rec), the constants each module's .olean lists, as the run's audit counted them.
- Release 3 in all: 133 modules, 29990 declarations (21094 theorem, 7516 def, 562 ctor, 409 inductive, 409 rec): release 2's totals plus the 14 modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.RegulationMenu | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 42 | 37 | `1da4943f1e297d63b9771ee1c946ba745038a7afbb6063ab59e297371e232793` |
| Lex.CorrelatedBenches | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 57 | 52 | `20056cbeb63463a3c552f588c281a3d441054d1e28610437d7386c456f2777ff` |
| Lex.AppealsOscillating | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 88 | 83 | `72e1d3db1e2d4ac43d8bdadf68b76ecaf8406e1afb54053bf0e4ceb7a37d124e` |
| Lex.BequestJoint | m21 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 66 | 61 | `18511d3e9d6978d6117d655621e6feeb35b0b2d6e008dda695a43ee10a6c08d9` |
| Lex.WithinRules | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 76 | 60 | `f675e2b39ec673d3e19572ac9dd440195baf9118d71fc2bdb09d350606800fca` |
| Lex.HumansOnly | m12 | Apple M1 Max | PASS | PASS (6.8 s, 0 warnings) | PASS | PASS | 157 | 112 | `0bc0e4cb15a0008d2d4be3252f378cb40bfc25f743c87f2125070bdde373ace3` |
| Lex.ForceDefence | m21 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 43 | 30 | `8f115a63f5c1ca18bf76f7bf08084a8fd14fad0ed452cee44dfe775fdf4aaf8b` |
| Lex.ChecksOrder | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 93 | 58 | `748e70deb8d904d5f85018b438e1c54bdb29d9542034734ba5142d0a75ed39e6` |
| Lex.QuickWins | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 43 | 36 | `f62fb0a5149fbd2daf6382344f75634bebfa65ed6eb7829cb49b34ad9e456901` |
| Lex.CoreInstances | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 38 | 30 | `664eafd3dd98035325bacaf7c2bdd64192904a9fa9f9a50ba9f6f0071e2f31f3` |
| Lex.ConstPremises | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 122 | 84 | `7fb02cc760c6348ded68d1ac6dceaf78a2034e7982498b683bab3f33c62af0b4` |
| Lex.StandardsBurdens | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 165 | 102 | `33a7e564cba840861c307cc1b562edcdfca0f9dc89b1290a946f0980916f9d81` |
| Lex.TermsEmergencies | m11 | Apple M1 Max | PASS | PASS (6.4 s, 0 warnings) | PASS | PASS | 288 | 175 | `5b014b957ffc6fe70a62a623602174ee5864b6d6089aa7a3c01f458bed96fb88` |
| Lex.VotingMath | m12 | Apple M1 Max | PASS | PASS (8.4 s, 0 warnings) | PASS | PASS | 149 | 109 | `fb14c19af4471995649f7d9c2bf07cd258f8297f5a37ac8d0485452ad204d806` |

## Release 4

**Verdict: VERIFIED**

- What: 4 added modules, `Lex.RetreatRegion`, `Lex.BurdensFunds`, `Lex.ExportRenewal`, `Lex.BequestFinite` (the sha256 of each source is in `verify.json`, under `release_4`). Git tree of `Lex/` in release 4: `3fc55add2eb7a6978c6a47d3bab75f671ebde077`.
- The other 133 modules: unchanged from release 3. Comparing the git trees of `Lex/` (release 3 `0917db4bd4881006aac630ad458ac7c8787038e9`, release 4 `3fc55add2eb7a6978c6a47d3bab75f671ebde077`), the only differences are the 4 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 133 were not re-verified: each module is verified once, and their records above stand.
- Where they come from: each added file is byte for byte the file of development commit `959600a71c7b24c10bf8bc0741be7ef7c5e6c9d8` (same sha256 and git blob as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 136 modules: the 4, and the 132 of release 3's development commit `aa976607a2d0422871391cf5801177485777e17b` unchanged (no file of `Lex/` differs between the two commits but the 4 added): the 14 added in release 3, byte for byte the released files, and the 118 of release 1 in their development form, which, with comments and docstrings removed, are identical to the released files (`Lex.AghionBolton` is not part of it).
- The run: the whole commit, all 136 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). 2026-12-12 06:05:59 PST to 2026-12-12 06:13:33 PST (8 min wall time), on 6 Macs: m11 (Apple M1 Max, 22 modules), m12 (Apple M1 Max, 20 modules), m21 (Apple M2 Ultra, 22 modules), m22 (Apple M2 Ultra, 25 modules), m41 (Apple M4 Pro, 24 modules), m42 (Apple M4 Pro, 23 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 4 modules: propext, Classical.choice, Quot.sound; no other.
- The same run counted, for the 118 modules of release 1 in their development form, 28316 declarations (19900 theorems), as release 1's record does, and for each of the 14 modules of release 3 the declarations release 3's record gives.
- Scan of the release 4 tree with `scripts/check_sources.py` (137 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 137): PASS. `audit/Audit.lean` now imports the 4 modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations of the 4: 360 (261 theorem, 87 def, 4 ctor, 4 inductive, 4 rec), the constants each module's .olean lists, as the run's audit counted them.
- Release 4 in all: 137 modules, 30350 declarations (21355 theorem, 7603 def, 566 ctor, 413 inductive, 413 rec): release 3's totals plus the 4 modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.RetreatRegion | m21 | Apple M2 Ultra | PASS | PASS (6.8 s, 0 warnings) | PASS | PASS | 80 | 57 | `20cf483b00f9ad3cf6c8f3d05d0e07d1e319e1b72550ede6399a24ee8c1e18f7` |
| Lex.BurdensFunds | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 143 | 100 | `d5af1aa7eeda9e402735d866808ede58a364e5e372b25069bfb88bb517436fc1` |
| Lex.ExportRenewal | m11 | Apple M1 Max | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 67 | 44 | `767243b1a1d967dc2b19ab4136736954d36be2d00ee275bbfaa4934237a149c1` |
| Lex.BequestFinite | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 70 | 60 | `e082020d780651059d5202231f9a75e5a9a583e484151a8772007e5ec02b36bd` |

## Release 5

**Verdict: VERIFIED**

- What: 8 added modules, `Lex.Bridges`, `Lex.JointSociety`, `Lex.WitnessesA`, `Lex.WitnessesB`, `Lex.WitnessesC`, `Lex.WitnessesD`, `Lex.WitnessesE`, `Lex.Witnesses` (the sha256 of each source is in `verify.json`, under `release_5`). Git tree of `Lex/` in release 5: `22225d240871438d2ca41584fa94bcf0bbad4f31`.
- The other 137 modules: unchanged from release 4. Comparing the git trees of `Lex/` (release 4 `3fc55add2eb7a6978c6a47d3bab75f671ebde077`, release 5 `22225d240871438d2ca41584fa94bcf0bbad4f31`), the only differences are the 8 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 137 were not re-verified: each module is verified once, and their records above stand.
- Where they come from: each added file is byte for byte the file of development commit `11652b8e0800c2d7c9a7938a2f87fac2c739e83c` (same sha256 and git blob as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 144 modules: the 8, the 18 added in releases 3 and 4, byte for byte the released files, and the 118 of release 1 in their development form, which, with comments and docstrings removed, are identical to the released files (`Lex.AghionBolton` is not part of it).
- The run: the whole commit, all 144 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). 2026-12-12 07:10:04 PST to 2026-12-12 07:18:03 PST (8 min wall time), on 6 Macs: m11 (Apple M1 Max, 23 modules), m12 (Apple M1 Max, 22 modules), m21 (Apple M2 Ultra, 23 modules), m22 (Apple M2 Ultra, 26 modules), m41 (Apple M4 Pro, 25 modules), m42 (Apple M4 Pro, 25 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 8 modules: propext, Classical.choice, Quot.sound; no other (`Lex.Witnesses` only imports the five parts and declares nothing).
- Warnings: `Lex.JointSociety` compiled with 58 linter warnings and `Lex.WitnessesD` with 2 (style linters: a `<;>` where `;` suffices, unused `simp` arguments); no error, no `sorry`. The other 6 compiled with none.
- The same run counted 30103 declarations for the commit's other 136 modules; with `Lex.AghionBolton`'s 247 (see "Release 2") they give release 4's 30350.
- Scan of the release 5 tree with `scripts/check_sources.py` (145 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 145): PASS. `audit/Audit.lean` now imports the 8 modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations of the 8: 897 (735 theorem, 147 def, 5 ctor, 5 inductive, 5 rec), the constants each module's .olean lists, as the run's audit counted them.
- Release 5 in all: 145 modules, 31247 declarations (22090 theorem, 7750 def, 571 ctor, 418 inductive, 418 rec): release 4's totals plus the 8 modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.Bridges | m12 | Apple M1 Max | PASS | PASS (9.7 s, 0 warnings) | PASS | PASS | 108 | 73 | `104770c2dab3afd9ad765d6ec92134f4267ba15dcc34314ed5efe9200ed8d9de` |
| Lex.JointSociety | m21 | Apple M2 Ultra | PASS | PASS (7.4 s, 58 warnings) | PASS | PASS | 399 | 308 | `d5fcb26632cfa54ee7678427ce6353c936eaed01845bc77daeeaeb510cb286c6` |
| Lex.WitnessesA | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 65 | 61 | `f3ee2b08f868c13e44f3811b4693ff9937026f884f37e7f125a77ffbebf117e5` |
| Lex.WitnessesB | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 96 | 83 | `ca6c5876c14885e1df66d15435a034e092f42fa89af39546d72cf1c73827370f` |
| Lex.WitnessesC | m41 | Apple M4 Pro | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 99 | 90 | `a85ddab42fb43e9f614c4087f65968bffb214904bd04c3b57fb36a47a7a2e7a0` |
| Lex.WitnessesD | m11 | Apple M1 Max | PASS | PASS (4.5 s, 2 warnings) | PASS | PASS | 70 | 66 | `f13324ea2cf57f4192b0bf43d0ea28b5e8b98a9237dd531281d75152277598ed` |
| Lex.WitnessesE | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 60 | 54 | `8d779057bc9fe0bfbe694609bcf7dd633f2a75ac8e1f68c898c8a1115406f5b6` |
| Lex.Witnesses | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 0 | 0 | `2c74fb9d8ad646f25ac0e7ad746e5c168bb9cf2b8880cbff8f1ee44b8f49b373` |

## Release 6

**Verdict: VERIFIED**

- What: 1 added module, `Lex.RankedRules` (the sha256 of its source is in `verify.json`, under `release_6`). Git tree of `Lex/` in release 6: `8993059b22c9948ac141c1f0bd1bb991718eb566`.
- The other 145 modules: unchanged from release 5. Comparing the git trees of `Lex/` (release 5 `22225d240871438d2ca41584fa94bcf0bbad4f31`, release 6 `8993059b22c9948ac141c1f0bd1bb991718eb566`), the only difference is the added file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 145 were not re-verified for this release: each module is verified once, and their records above stand.
- Where it comes from: the added file is byte for byte the file of development commit `54596a243f045da8a6af73c0ec60d7acedc11ba3` (sha256 `cb06aa5b1ae98496fcc61fad7b5272178f8f20625ebc259ffe8707f46be40322`, git blob `87a17bed2ca5e329dec70404fb30df5553cf7921`, as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 145 modules: `Lex.RankedRules` and the 144 of release 5's development commit `11652b8e0800c2d7c9a7938a2f87fac2c739e83c`, unchanged (the 26 added in releases 3 to 5, byte for byte the released files, and the 118 of release 1 in their development form, which, with comments and docstrings removed, are identical to the released files; `Lex.AghionBolton` is not part of it).
- The run: the whole commit, all 145 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 144 modules of release 5 that the commit holds; only `Lex.RankedRules` is recorded here as verified for release 6. 2026-12-12 13:33:21 PST to 2026-12-12 13:41:44 PST (8 min wall time), on 6 Macs: m11 (Apple M1 Max, 23 modules), m12 (Apple M1 Max, 22 modules), m21 (Apple M2 Ultra, 23 modules), m22 (Apple M2 Ultra, 27 modules), m41 (Apple M4 Pro, 25 modules), m42 (Apple M4 Pro, 25 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the module: propext, Classical.choice, Quot.sound; no other.
- Warnings: none; no error, no `sorry`.
- The same run counted 31000 declarations for the commit's other 144 modules; with `Lex.AghionBolton`'s 247 (see "Release 2") they give release 5's 31247.
- Scan of the release 6 tree with `scripts/check_sources.py` (146 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 146): PASS. `audit/Audit.lean` now imports `Lex.RankedRules`, so `scripts/verify.sh` audits it with the release's procedure.
- Declarations of the module: 201 (101 theorem, 85 def, 5 ctor, 5 inductive, 5 rec), the constants its .olean lists, as the run's audit counted them.
- Release 6 in all: 146 modules, 31448 declarations (22191 theorem, 7835 def, 576 ctor, 423 inductive, 423 rec): release 5's totals plus the module's.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.RankedRules | m22 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 201 | 101 | `630c145182b881c74d5cf88097f24e4f47850744b4d854738cd79407e0b7567d` |

## Release 7

**Verdict: VERIFIED**

- What: 1 changed module, `Lex.RankedRules`, comments only (the sha256 of its source is in `verify.json`, under `release_7`). Git tree of `Lex/` in release 7: `a861bfd1492c44a2485c861a72dd8b0b9c40bb45`.
- The other 145 modules: unchanged from release 6. Comparing the git trees of `Lex/` (release 6 `8993059b22c9948ac141c1f0bd1bb991718eb566`, release 7 `a861bfd1492c44a2485c861a72dd8b0b9c40bb45`), the only difference is the changed file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 145 were not re-verified for this release: each module is verified once, and their records above stand.
- Where it comes from: the changed file is byte for byte the file of development commit `7aafefac54524582941f8ddff01934ea34425358` (sha256 `240a0570f496a02a0bebcc3dfaa6bb6afe43ff9ec585f9da85e5d784edf8f4c5`, git blob `332d9a5075c654b308a202d895388f81e22f0f63`), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit differs from release 6's development commit `54596a243f045da8a6af73c0ec60d7acedc11ba3` in comments only.
- The run: the whole commit, all 145 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1. 2026-12-12 16:56:02 PST to 2026-12-12 17:05:19 PST (9 min wall time), on 6 Macs: m11 (Apple M1 Max, 23 modules), m12 (Apple M1 Max, 22 modules), m21 (Apple M2 Ultra, 23 modules), m22 (Apple M2 Ultra, 27 modules), m41 (Apple M4 Pro, 25 modules), m42 (Apple M4 Pro, 25 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); every dependency .olean used has the sha256 its verifier recorded; each Mac compiled the commit's own source: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the module: propext, Classical.choice, Quot.sound; no other. 201 declarations, as in release 6.
- Warnings: none; no error, no `sorry`.
- Scan of the release 7 tree with `scripts/check_sources.py` (146 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 146): PASS.

## Release 8

**Verdict: VERIFIED**

- What: 20 added modules, `Lex.StopLoss`, `Lex.EqualizeBound`, `Lex.CourtsChain`, `Lex.CopiesPair`, `Lex.SharesGain`, `Lex.SharesGainII`, `Lex.MarketGaps`, `Lex.MarketGapsII`, `Lex.MarketGapsIII`, `Lex.CourtsGaps`, `Lex.CivilGaps`, `Lex.CivilGapsII`, `Lex.TaxGaps`, `Lex.TaxGaps2`, `Lex.IntlGaps`, `Lex.IntlGaps2`, `Lex.ConstGaps`, `Lex.ConstGapsII`, `Lex.ConstGapsIII`, `Lex.CriminalGaps` (the sha256 of each source is in `verify.json`, under `release_8`). Git tree of `Lex/` in release 8: `e9983115c4681ec1daabe7b63963c798373d1298`.
- The other 146 modules: unchanged from release 7. Comparing the git trees of `Lex/` (release 7 `a861bfd1492c44a2485c861a72dd8b0b9c40bb45`, release 8 `e9983115c4681ec1daabe7b63963c798373d1298`), the only differences are the 20 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 146 were not re-verified for this release: each module is verified once, and their records above stand.
- Where they come from: each added file is byte for byte the file of development commit `5a0e6d0f38aebab08cc5adfeabbcb2cf1dc0459e` (same sha256 and git blob as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 165 modules: the 20, and the 145 of release 7's development commit `7aafefac54524582941f8ddff01934ea34425358` unchanged (no file of `Lex/` differs between the two commits but the 20 added): the 27 added or changed in releases 3 to 7, byte for byte the released files, and the 118 of release 1 in their development form, which, with comments and docstrings removed, are identical to the released files (`Lex.AghionBolton` is not part of it).
- The run: the whole commit, all 165 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 145 modules of release 7 that the commit holds; only the 20 are recorded here as verified for release 8. 2026-12-12 18:40:36 PST to 2026-12-12 18:51:17 PST (10 min wall time), on 6 Macs: m11 (Apple M1 Max, 27 modules), m12 (Apple M1 Max, 25 modules), m21 (Apple M2 Ultra, 26 modules), m22 (Apple M2 Ultra, 29 modules), m41 (Apple M4 Pro, 30 modules), m42 (Apple M4 Pro, 28 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 20 modules: propext, Classical.choice, Quot.sound; no other.
- Warnings: `Lex.MarketGaps` and `Lex.MarketGapsII` compiled with 2 linter warnings each (style linters: a `<;>` where `;` suffices); no error, no `sorry`. The other 18 compiled with none.
- The same run counted 31201 declarations for the commit's other 145 modules; with `Lex.AghionBolton`'s 247 (see "Release 2") they give release 7's 31448.
- Scan of the release 8 tree with `scripts/check_sources.py` (166 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 166): PASS. `audit/Audit.lean` now imports the 20 modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations of the 20: 1753 (1266 theorem, 401 def, 32 ctor, 27 inductive, 27 rec), the constants each module's .olean lists, as the run's audit counted them.
- Release 8 in all: 166 modules, 33201 declarations (23457 theorem, 8236 def, 608 ctor, 450 inductive, 450 rec): release 7's totals plus the 20 modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.StopLoss | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 48 | 37 | `2fe5fe9da228db2100a20aceb130bb0175cb3809b1d818e66fd76753e1a27ca6` |
| Lex.EqualizeBound | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 14 | 13 | `25bcb9880c86877f776dcb4c8f4e736bd7bf8d7e222664a02bc4f2107a10e916` |
| Lex.CourtsChain | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 274 | 163 | `b10730c1b979ad9f71de1a31d3f8633656ae53b3a0eb65ba90971704ef762a3d` |
| Lex.CopiesPair | m41 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 193 | 143 | `7669b957646cbc7000207922be9519ab6386dc312d1eb59849768fa0e5e36e4c` |
| Lex.SharesGain | m12 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 129 | 117 | `4f8fad904941279a0cc43de2fbb9e40271409a37bce551eabe8a7e1c5da0ef6e` |
| Lex.SharesGainII | m12 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 131 | 131 | `71c45fd44c80b108f01e1ade19ec6835cdb93c77d7e4cb90cec0caa5138db2e6` |
| Lex.MarketGaps | m21 | Apple M2 Ultra | PASS | PASS (3.8 s, 2 warnings) | PASS | PASS | 75 | 54 | `d08db3806918510eb486d25218b64b78fac94351ec494ac4363e10f48bc875fe` |
| Lex.MarketGapsII | m21 | Apple M2 Ultra | PASS | PASS (4.6 s, 2 warnings) | PASS | PASS | 23 | 20 | `284fcd564417cc5986d4aba06ebb8180ad3597ba1d2eba2ae8e72e775e68e25a` |
| Lex.MarketGapsIII | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 29 | 25 | `5765dd9572e9724096e492d6c7ec4b861dd5f036ef9cf18088ad69b63512d9b9` |
| Lex.CourtsGaps | m22 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 82 | 73 | `fe2acf249f434ea49de8500c2994e53332a4a74ff86bc3dfdbfda66d75da027b` |
| Lex.CivilGaps | m22 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 49 | 29 | `5ff72c887d3324d7b39637b12349a98454025b3b3d09acacdd6654efb26809c6` |
| Lex.CivilGapsII | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 164 | 101 | `abd366eed2441c02c4279ecd28f5f7574d9f94895016f890d50b57c9d7f76958` |
| Lex.TaxGaps | m41 | Apple M4 Pro | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 70 | 57 | `e0d4fb59604c3e64a5c829c3e8a9398cc0a3f4601abed82cc3d500f22b8017cc` |
| Lex.TaxGaps2 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 7 | 7 | `c348c4b1aebb4d86e398a6d7c21d219142dc691ffb2820d32f71a2dee78b6d2d` |
| Lex.IntlGaps | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 122 | 77 | `742f473fcbe178b91bec86280ebe6f53954e9e50513935efd4a74e73cc073d96` |
| Lex.IntlGaps2 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 23 | 21 | `ec244c69a9433d783ae8a9d58c78f72893a22fba46b19d8d886f3467f5206c83` |
| Lex.ConstGaps | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 34 | 30 | `26fe233df615239b163bef5713084682765aec9be169d5923c65b04ca6db3870` |
| Lex.ConstGapsII | m11 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 33 | 29 | `af4c5d2808172f52b8f58ed9e86deda8a049ace2d1b38e4fc4b71d711f6828d8` |
| Lex.ConstGapsIII | m12 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 26 | 17 | `cc01479ccc1a4c203633f270d8295b259c1d182059101445bcda0aa38bfd20a1` |
| Lex.CriminalGaps | m42 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 227 | 122 | `4938bb1c0f616525ee1d334ac2e5fd6e28e676ae860ef68761c9fe88d481449a` |

## Release 9

**Verdict: VERIFIED**

- What: 74 added modules (`Lex.JointAllBound`, `Lex.BoundedTransfers`, `Lex.BoundedTransfersModel`, the 51 modules of `Lex/Bounded/`, `Lex.BoundedDerived`, `Lex.BoundedRedistributable`, `Lex.BoundedRedistributableModel`, `Lex.JointAll`, `Lex.JointAllIISociety`, `Lex.JointAllIICore`, `Lex.JointAllII`, `Lex.JointAllIIMore`, `Lex.JointAllIIBound`, `Lex.CounterConst`, `Lex.CounterCourts`, `Lex.CounterCriminal`, `Lex.CounterCivil`, `Lex.CounterMarket`, `Lex.CounterTax`, `Lex.CounterIntl` and the four audit modules `Lex.BoundedTransfersAudit`, `Lex.BoundedDerivedAudit`, `Lex.BoundedRedistributableAudit`, `Lex.JointAllIIAudit`), and 112 modules whose comments changed: article and paragraph numbers follow the code's clean numbering, and the steps of the cascade run from 1 to 6. No declaration, statement or proof of a changed module changed. The lists, and the sha256 and git blob of each source, are in `verify.json`, under `release_9`. Git tree of `Lex/` in release 9: `70482ca85ec28b1b68460a9714e5e0cbd090a652`.
- The other 54 modules: unchanged from release 8. Comparing the git trees of `Lex/` (release 8 `e9983115c4681ec1daabe7b63963c798373d1298`, release 9 `70482ca85ec28b1b68460a9714e5e0cbd090a652`), the only differences are the 74 added files and the 112 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 54 were not re-verified for this release: each module is verified once, and their records above stand.
- Where they come from: development commit `3bc41acee064bff08b92606706f7afe9a7ca9d3a` (git tree of `Lex/` `f3723e46503fdcdb60dffc8380c9d2137b5f2d8f`), which holds 239 modules: every module of release 9 but `Lex.AghionBolton`. Of the 186 added or changed files, 99 are byte for byte the commit's (same sha256 and git blob as the run below recorded). The other 87 (10 added, 77 changed) differ from the commit's files in comments and docstrings only: their comments are cleaned as release 1's were, and with comments and docstrings removed (the stripper of `scripts/check_sources.py`; blank lines and trailing spaces ignored) they are identical to the commit's. So compared, all 239 modules of the commit are identical to the released files of the same name. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte the commit's. The .olean and .ilean sha256 in `verify.json` are those the run recorded for the commit's files; a file whose docstrings differ compiles to an .olean that differs in its docstrings and source positions, not in its declarations.
- The run: the whole commit, all 239 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 54 unchanged modules that the commit holds; only the 186 are recorded here as verified for release 9. 2026-12-12 20:23:47 PST to 2026-12-12 20:35:23 PST (11 min wall time), on 6 Macs: m11 (Apple M1 Max, 37 modules), m12 (Apple M1 Max, 41 modules), m21 (Apple M2 Ultra, 36 modules), m22 (Apple M2 Ultra, 40 modules), m41 (Apple M4 Pro, 46 modules), m42 (Apple M4 Pro, 39 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 186 modules: propext, Classical.choice, Quot.sound; no other.
- Warnings: ten added modules compiled with linter warnings, 83 in all (`Lex.JointAllIICore` 17, `Lex.CounterConst` 16, `Lex.JointAllIIMore` 12, `Lex.JointAllIISociety` 11, `Lex.JointAll` 10, `Lex.JointAllIIBound` 10, `Lex.JointAllII` 3, `Lex.CounterCourts` 2, `Lex.BoundedTransfers` 1, `Lex.JointAllBound` 1): names the library has deprecated (`if_pos`, `if_neg`), unused simp arguments, and style linters; of the changed modules, `Lex.JointSociety` (58) and `Lex.MarketGaps` (2) compiled with linter warnings as well, their code unchanged. No error, no `sorry`.
- Scan of the release 9 tree with `scripts/check_sources.py` (240 modules, `Lex/Bounded/` included, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 240): PASS. `audit/Audit.lean` now imports the 74 modules, so `scripts/verify.sh` audits them with the release's procedure; `scripts/check_sources.py` and `scripts/check_audit.py` read the modules of `Lex/Bounded/`.
- Declarations of the 74: 1006 (867 theorem, 136 def, 1 ctor, 1 inductive, 1 rec), the constants each module's .olean lists, as the run's audit counted them. The changed modules' declarations are unchanged; the same run counted 32954 declarations for the commit's 165 modules of release 8, which with `Lex.AghionBolton`'s 247 (see "Release 2") give release 8's 33201.
- Release 9 in all: 240 modules, 34207 declarations (24324 theorem, 8372 def, 609 ctor, 451 inductive, 451 rec): release 8's totals plus the 74 modules'.

## Release 10

**Verdict: VERIFIED**

- What: 3 added modules, `Lex.Review4.Inheritance`, `Lex.Review4.Threshold` and `Lex.Review4.RestrictedTrial` (in the subdirectory `Lex/Review4/`), and 2 modules whose docstrings changed, `Lex.Bounded.Contracts` and `Lex.Bounded.MarketGapsII`: they now say that the remaining hypotheses are stated in each declaration, and name the reach hypothesis (`hreach`) of the results that need an exact scheme. No declaration, statement or proof of a changed module changed. The sha256 and git blob of each source are in `verify.json`, under `release_10`. Git tree of `Lex/` in release 10: `bfd83ab0e24b8e94dd115d377b464549da2389a7`.
- The other 238 modules: unchanged from release 9. Comparing the git trees of `Lex/` (release 9 `70482ca85ec28b1b68460a9714e5e0cbd090a652`, release 10 `bfd83ab0e24b8e94dd115d377b464549da2389a7`), the only differences are the 3 added files and the 2 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 238 were not re-verified for this release: each module is verified once, and their records above stand.
- Where they come from: development commit `7093d159d5990ac0d34741dd2e8735ab6160bcc4` (git tree of `Lex/` `03ffac23af18e786ab462678d955d457a113e4e6`), which holds 242 modules: every module of release 10 but `Lex.AghionBolton`. It differs from release 9's development commit `3bc41acee064bff08b92606706f7afe9a7ca9d3a` in the same 5 files of `Lex/` only. Of the 5 added or changed files, 3 (`Lex.Review4.Threshold`, `Lex.Bounded.Contracts`, `Lex.Bounded.MarketGapsII`) are byte for byte the commit's (same sha256 and git blob as the run below recorded). The other 2 (`Lex.Review4.Inheritance`, `Lex.Review4.RestrictedTrial`, both added) differ from the commit's files in comments only: their comments are cleaned as release 1's were, and with comments and docstrings removed (the stripper of `scripts/check_sources.py`; blank lines and trailing spaces ignored) they are identical to the commit's. So compared, all 242 modules of the commit are identical to the released files of the same name. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte the commit's. The .olean and .ilean sha256 in `verify.json` are those the run recorded for the commit's files; a file whose comments differ compiles to an .olean that may differ in its docstrings and source positions, not in its declarations.
- The run: the whole commit, all 242 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 237 unchanged modules that the commit holds; only the 5 are recorded here as verified for release 10. 2026-12-12 23:12:12 PST to 2026-12-12 23:24:10 PST (11 min wall time), on 6 Macs: m11 (Apple M1 Max, 37 modules), m12 (Apple M1 Max, 42 modules), m21 (Apple M2 Ultra, 36 modules), m22 (Apple M2 Ultra, 40 modules), m41 (Apple M4 Pro, 47 modules), m42 (Apple M4 Pro, 40 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 5 modules: propext, Classical.choice, Quot.sound; no other.
- Warnings: none; the 5 modules compiled with no warning, no error and no `sorry`.
- Scan of the release 10 tree with `scripts/check_sources.py` (243 modules, `Lex/Bounded/` and `Lex/Review4/` included, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 243): PASS. `audit/Audit.lean` now imports the 3 added modules, so `scripts/verify.sh` audits them with the release's procedure; `scripts/check_sources.py` and `scripts/check_audit.py` read the modules of `Lex/Review4/`.
- Declarations of the 3 added modules: 146 (98 theorem, 39 def, 3 ctor, 3 inductive, 3 rec), the constants each module's .olean lists, as the run's audit counted them. The changed modules' declarations are unchanged (`Lex.Bounded.Contracts` 2, `Lex.Bounded.MarketGapsII` 1, as in release 9); the same run counted 33960 declarations for the commit's other 239 modules, which with `Lex.AghionBolton`'s 247 (see "Release 2") give release 9's 34207.
- Release 10 in all: 243 modules, 34353 declarations (24422 theorem, 8411 def, 612 ctor, 454 inductive, 454 rec): release 9's totals plus the 3 added modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.Review4.Inheritance | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 29 | 24 | `fdfcc12dd112e268f17d41b8352770fcefa11fa27f9e25cdf9c9cbaa6f1b55d0` |
| Lex.Review4.Threshold | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 37 | 34 | `ceaeb64fedfd44ddfb3de8b7194f4ae5022a044d618d931294de161f03b61ed3` |
| Lex.Review4.RestrictedTrial | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 80 | 40 | `3fd95eb54f9a34ebe9a801707c1f67ca153a6b1fde39a9b54cd3f2fba7487f85` |
| Lex.Bounded.Contracts | m41 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 2 | 2 | `3c4dd454709bd1d4f59bf243429cb6c33d29748bef66d071732afa09a88a9756` |
| Lex.Bounded.MarketGapsII | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 1 | 1 | `a209b6fd0fe8ec59d7761e3009861de34034957d939cc68d83706bb72d091a25` |

## Release 11

**Verdict: VERIFIED**

- What: 1 added module, `Lex.Application` (the sha256 and git blob of its source are in `verify.json`, under `release_11`). Git tree of `Lex/` in release 11: `df9a4048bd423f0f7587c8904a647df0fc31cc83`. Outside `Lex/`, the release removes `scripts/__pycache__/check_sources.cpython-315.pyc`, a compiled copy of `scripts/check_sources.py` that release 9 committed by mistake and that no step uses, and `.gitignore` now ignores `__pycache__/`.
- The other 243 modules: unchanged from release 10. Comparing the git trees of `Lex/` (release 10 `bfd83ab0e24b8e94dd115d377b464549da2389a7`, release 11 `df9a4048bd423f0f7587c8904a647df0fc31cc83`), the only difference is the added file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 243 were not re-verified for this release: each module is verified once, and their records above stand.
- Where it comes from: the added file is byte for byte the file of development commit `5d1b774ae03275bdb77764585c45d05b3610ca9d` (git tree of `Lex/` `154588527c6099b489884f0832d4f57c738f8fc6`; same sha256 and git blob as the run below recorded), and `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte that commit's. The commit holds 243 modules: every module of release 11 but `Lex.AghionBolton`. It differs from release 10's development commit `7093d159d5990ac0d34741dd2e8735ab6160bcc4` in the added file only of `Lex/`, so, as there, all its other modules are byte for byte or, with comments and docstrings removed, identical to the released files of the same name.
- The run: the whole commit, all 243 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 242 other modules that the commit holds; only `Lex.Application` is recorded here as verified for release 11. 2026-12-12 23:35:46 PST to 2026-12-12 23:48:06 PST (12 min wall time), on 6 Macs: m11 (Apple M1 Max, 38 modules), m12 (Apple M1 Max, 42 modules), m21 (Apple M2 Ultra, 36 modules), m22 (Apple M2 Ultra, 40 modules), m41 (Apple M4 Pro, 47 modules), m42 (Apple M4 Pro, 40 modules). `Lex.Application` ran on m11 (Apple M1 Max). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by `Lex.Application`: propext, Classical.choice, Quot.sound; no other. The audit recorded, and did not fail on, the two compiler attributes Lean itself generates for the constructor index of the inductive type `Application.Policy` (`implemented_by` on `Application.Policy.ctorIdx`, `unsafe` on its `_impl`); neither is in the source, which the scan found clean.
- Warnings: none; `Lex.Application` compiled with no warning, no error and no `sorry`.
- Scan of the release 11 tree with `scripts/check_sources.py` (244 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 244): PASS. `audit/Audit.lean` now imports `Lex.Application`, so `scripts/verify.sh` audits it with the release's procedure.
- Declarations of `Lex.Application`: 87 (53 theorem, 29 def, 3 ctor, 1 inductive, 1 rec), the constants its .olean lists, as the run's audit counted them. The same run counted 34106 declarations for the commit's other 242 modules, which with `Lex.AghionBolton`'s 247 (see "Release 2") give release 10's 34353.
- Release 11 in all: 244 modules, 34440 declarations (24475 theorem, 8440 def, 615 ctor, 455 inductive, 455 rec): release 10's totals plus `Lex.Application`'s.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.Application | m11 | Apple M1 Max | PASS | PASS (5.1 s, 0 warnings) | PASS | PASS | 87 | 53 | `1945ccad2ed883fdc9c2b1693eb7e6c9d4dea71217e67e55c0384244c255bb02` |

## Release 12

**Verdict: VERIFIED**

- What: 6 added modules, `Lex.VeilChoices`, `Lex.VeilRanked`, `Lex.VeilAnimals`, `Lex.Review5`, `Lex.Review6` and `Lex.Review7` (the sha256 and git blob of each source are in `verify.json`, under `release_12`). Git tree of `Lex/` in release 12: `a61fde8a58ac302ebac1a812da65638179a0bd06`.
- The other 244 modules: unchanged from release 11. Comparing the git trees of `Lex/` (release 11 `df9a4048bd423f0f7587c8904a647df0fc31cc83`, release 12 `a61fde8a58ac302ebac1a812da65638179a0bd06`), the only differences are the 6 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 244 were not re-verified for this release: each module is verified once, and their records above stand.
- Where they come from: development commit `bc56533040720be0b406775e852d4000a8e0bf25` (git tree of `Lex/` `1889e4ae4cd0d5047df8316fe5146b27633d1a96`), which holds 249 modules: every module of release 12 but `Lex.AghionBolton`. It differs from release 11's development commit `5d1b774ae03275bdb77764585c45d05b3610ca9d` in the 6 added files only of `Lex/` (they landed in six commits; the run below verified the commit that holds them all, as one tree). Of the 6, 1 (`Lex.Review5`) is byte for byte the commit's (same sha256 and git blob as the run below recorded). The other 5 differ from the commit's files in comments only: their comments are cleaned as release 1's were (references to an internal list of open questions and to the reviews' internal numbering removed), and with comments and docstrings removed (the stripper of `scripts/check_sources.py`; blank lines and trailing spaces ignored) they are identical to the commit's. So compared, all 249 modules of the commit are identical to the released files of the same name. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte the commit's. The .olean and .ilean sha256 in `verify.json` are those the run recorded for the commit's files; a file whose comments differ compiles to an .olean that may differ in its docstrings and source positions, not in its declarations.
- The run: the whole commit, all 249 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 243 other modules that the commit holds; only the 6 are recorded here as verified for release 12. 2026-12-13 02:26:39 PST to 2026-12-13 02:38:33 PST (11 min wall time), on 6 Macs: m11 (Apple M1 Max, 38 modules), m12 (Apple M1 Max, 42 modules), m21 (Apple M2 Ultra, 38 modules), m22 (Apple M2 Ultra, 41 modules), m41 (Apple M4 Pro, 48 modules), m42 (Apple M4 Pro, 42 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 6 modules: propext, Classical.choice, Quot.sound; no other.
- Warnings: none; the 6 modules compiled with no warning, no error and no `sorry`.
- Scan of the release 12 tree with `scripts/check_sources.py` (250 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 250): PASS. `audit/Audit.lean` now imports the 6 modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations of the 6: 289 (194 theorem, 86 def, 3 ctor, 3 inductive, 3 rec), the constants each module's .olean lists, as the run's audit counted them. The same run counted 34193 declarations for the commit's other 243 modules, which with `Lex.AghionBolton`'s 247 (see "Release 2") give release 11's 34440.
- Release 12 in all: 250 modules, 34729 declarations (24669 theorem, 8526 def, 618 ctor, 458 inductive, 458 rec): release 11's totals plus the 6 modules'.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.VeilChoices | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 90 | 41 | `f3659b559829aec4bb097d1c89c257031bcf56007778ba7a2255f0f293e5fdaa` |
| Lex.VeilRanked | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 43 | 38 | `f361a49ac1fb58ab6b32445aabe2e8d7e64a41381ee9fc9cef46e0154e443379` |
| Lex.VeilAnimals | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 72 | 51 | `27058611395145844708b2956514e5405ad4ec6d3c916c04979ae9120d95ee32` |
| Lex.Review5 | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 56 | 38 | `3757aba2609995df3ddad3808e8141ef34872cb7565eb2952f77c3457a02113f` |
| Lex.Review6 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 17 | 15 | `1572b83b16da69f0ef6139812b461c0de6b0f1198881f3ec8697c049a42174a7` |
| Lex.Review7 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 11 | 11 | `c0031e85b1277726c77c595fff41fe8c88672d952aafb3cea8a9fc117657e411` |

## Release 13

**Verdict: VERIFIED**

- What: the core's order of preference changed. `Contract.Prefers`, `Contract.PrefersP` and `OpenVeil.Prefers` put the horizon before the chooser: a law is preferred when, beyond some horizon, every chooser weakly prefers it (one horizon for every chooser), where they read: every chooser weakly prefers it beyond some horizon (the horizon could depend on the chooser). The strict half of `Superior` is unchanged in form. 73 modules changed with it (the core `Lex.Axioms` and 72 others; the list, and the sha256 and git blob of each source, are in `verify.json`, under `release_13`), and 7 modules are added: `Lex.ContinuumExistence`, `Lex.FoundationsGaps`, `Lex.Mergers`, `Lex.ModelCertify`, `Lex.Recount`, `Lex.StatusLifts`, `Lex.UniformHorizon`. Git tree of `Lex/` in release 13: `86e3e096f4a99b4b8c719fa517dd00ef159cc112`.
- Statements that changed: the three definitions; and the statements that restate the order: `HumansOnly.prefers_iff_plain` and `HumansOnly.superior_iff_plain` (right-hand sides), `Proportionality.Settled` (a definition: the uniform preference, or some chooser strictly against it), `ConstPremises.superior_iff_twoOutcome` (hypothesis `hrej`), `ConstPremises.rejects_of_sorted` (first conjunct of the conclusion, now stronger), `CostBenefit.prefers_of_weighted` (hypothesis `h`), `RetreatRegion.prefers_iff_of_eq` and `RetreatRegion.superior_iff_of_eq` (hypothesis `hD`); in each, "for every chooser, beyond some horizon" became "beyond some horizon, for every chooser". No statement was found false under the new order, and no declaration was renamed. Lemmas giving one horizon for every chooser were added (among them `Catastrophe.chooser_chord_bound`, `Catastrophe.eventually_prefers_uniform`, `Catastrophe.eventually_cautious_uniform`, `LongRun.dying_prefers_recurring_uniform`, and the `Prefers.apply`, `Prefers.of_forall`, `Prefers.of_ge` of the core); the per-chooser lemmas are kept. The other proofs changed, their statements not.
- The other 177 modules: unchanged from release 12. Comparing the git trees of `Lex/` (release 12 `a61fde8a58ac302ebac1a812da65638179a0bd06`, release 13 `86e3e096f4a99b4b8c719fa517dd00ef159cc112`), the only differences are the 7 added files and the 73 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 177 were not re-verified for this release: each module is verified once, and their records above stand.
- Where they come from: development commit `2af7e9cec1471f615854abde9aa1da11e6c18ea6` (git tree of `Lex/` `d85940d6889b144cda737eecb0f29a57e7745a8e`), which holds 256 modules: every module of release 13 but `Lex.AghionBolton`. Of the 80 added or changed files, 23 are byte for byte the commit's (same sha256 and git blob as the run below recorded). The other 57 differ from the commit's files in comments and docstrings only: they are the commit's changes applied to the released files, whose comments were cleaned as release 1's were, and the comments of the added files are cleaned likewise; with comments and docstrings removed (the stripper of `scripts/check_sources.py`; blank lines and trailing spaces ignored) they are identical to the commit's. So compared, all 256 modules of the commit are identical to the released files of the same name. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte the commit's. The .olean and .ilean sha256 in `verify.json` are those the run recorded for the commit's files; a file whose comments differ compiles to an .olean that may differ in its docstrings and source positions, not in its declarations.
- The run: the whole commit, all 256 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 176 unchanged modules that the commit holds; only the 80 are recorded here as verified for release 13. 2026-12-13 04:43:11 PST to 2026-12-13 04:55:22 PST (12 min wall time), on 6 Macs: m11 (Apple M1 Max, 39 modules), m12 (Apple M1 Max, 42 modules), m21 (Apple M2 Ultra, 43 modules), m22 (Apple M2 Ultra, 42 modules), m41 (Apple M4 Pro, 48 modules), m42 (Apple M4 Pro, 42 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded: yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the 80 modules: propext, Classical.choice, Quot.sound; no other. The audit recorded, and did not fail on, the compiler attributes Lean itself generates for the constructor index of an inductive type (`implemented_by` on `ctorIdx`, `unsafe` on its `_impl`), in 10 of the changed modules; none is in a source, which the scan found clean. They are listed per module in `verify.json`.
- Warnings: `Lex.MarketGapsII` compiled with 2 linter warnings (style linters, as in release 8); no error, no `sorry`. The other 79 compiled with none.
- Scan of the release 13 tree with `scripts/check_sources.py` (257 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 257): PASS. `audit/Audit.lean` now imports the 7 added modules, so `scripts/verify.sh` audits them with the release's procedure.
- Declarations: the 7 added modules hold 205 (147 theorem, 49 def, 3 ctor, 3 inductive, 3 rec); the 73 changed modules hold 17284, against 17254 in release 12 (the lemmas added for the uniform horizon); the constants each module's .olean lists, as the run's audit counted them. For each of the 176 unchanged modules of the commit, the run counted the same declarations as release 12's verification.
- Release 13 in all: 257 modules, 34964 declarations (24846 theorem, 8575 def, 621 ctor, 461 inductive, 461 rec): the run's count of the commit's 256 modules plus `Lex.AghionBolton`'s 247 (see "Release 2"), which equals release 12's totals with the changed modules' counts replaced and the added modules' added.

| Module | Kind | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|---|
| Lex.ContinuumExistence | added | m21 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 31 | 26 | `2bd32fa079b48072ff219506d3d6a141c850eafb95c9b2ec190f0a36641efd1d` |
| Lex.FoundationsGaps | added | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 13 | 13 | `135b09750ab726b9cb0cd3cfa16e03f12504d517fd306c9911c709f410083e3d` |
| Lex.Mergers | added | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 14 | 14 | `0bfff6ecf77021517ac4a971900a2033bd95ab95af6eb5a04668233e2e01717f` |
| Lex.ModelCertify | added | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 34 | 22 | `5ae5d1a1402a56a78590fe14ae2c509eff5dd470907e7f3c898b2c48b917d3ac` |
| Lex.Recount | added | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 43 | 25 | `880f5918c3b708dea1b7f2646ca5ca59f45589cab17134ab18896c0b8a7500d2` |
| Lex.StatusLifts | added | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 32 | 22 | `ac73ccc21d0827a58ec25319167a2d46bfd4b2de3d433e0e8f7863409d2794ed` |
| Lex.UniformHorizon | added | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 38 | 25 | `74b569402b0a60dcaa5b04c912aeeedc889516e2f195a59ad74247ec0219705e` |
| Lex.AIGovernance | changed | m12 | Apple M1 Max | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 200 | 176 | `d4aa8396bb7af73d7d13d10e2522e495f8c3ca4a01a6a2d98784bfd201e5e6c1` |
| Lex.Axioms | changed | m22 | Apple M2 Ultra | PASS | PASS (15.2 s, 0 warnings) | PASS | PASS | 1805 | 1060 | `6c8fdb3acf19073778131af87643899e17406ad8fbd98894ad88be885e0be76b` |
| Lex.BasicIncome | changed | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 121 | 99 | `a04974e78ab989890520add5a2131540ed5f6a8ae22b00856e03cb1a30d794d4` |
| Lex.BenchmarkGaps | changed | m21 | Apple M2 Ultra | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 170 | 132 | `9058d77a6a26b3776bad4269147b87988346dea4f309105d7181ef2605918a90` |
| Lex.BenchmarkGapsII | changed | m42 | Apple M4 Pro | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 141 | 117 | `a673e4a14f2a7524e1b624b3744cb2d4a6e755bdc8eb7b7933bf5843243c1699` |
| Lex.Bottlenecks | changed | m42 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 220 | 188 | `5311dc916ea69cbaf1c77615b3ed23bee51a764914527ab74016888b5d50166c` |
| Lex.Bridges | changed | m12 | Apple M1 Max | PASS | PASS (9.8 s, 0 warnings) | PASS | PASS | 109 | 74 | `c14ba453c98d682a70de6b80daf672dfcf6c96545883e49faedc6ee68b9a9c3d` |
| Lex.BurdensFunds | changed | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 143 | 100 | `2bda37007b35f4450e8fdcdd99a37f8f0d14eafc9aef931185a4b6dba8bc1e44` |
| Lex.Catastrophe | changed | m12 | Apple M1 Max | PASS | PASS (6.1 s, 0 warnings) | PASS | PASS | 348 | 249 | `939ffeb8a1648160185fc5158c1111c51ad44cb329ff73a3aae6ec29c487598c` |
| Lex.Checks | changed | m41 | Apple M4 Pro | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 307 | 212 | `d3183a5fc14f5fed73643880c5044b29eca6128931044ad190e8a309d14cf554` |
| Lex.ChecksOrder | changed | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 93 | 58 | `51237905c3bc75e7873a359402ac27be4e03bd21038efe63627af7cda0c62d8f` |
| Lex.Concentration | changed | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 244 | 179 | `050732349b4c3124b89fb9f0308f80ade5df2f50061d77c71c1f090c6d89fc70` |
| Lex.ConstGaps | changed | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 34 | 30 | `342100db06999286726195427a2e40e2a2aa6bea5e89fc957a5f5211b6ba18f6` |
| Lex.ConstPremises | changed | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 122 | 84 | `64110c35750ed9fe58a775eb393464c8627b8b1c5cd443d9ed9fc1d00b97a414` |
| Lex.CopiesPair | changed | m41 | Apple M4 Pro | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 194 | 144 | `6b6755079370855c968a00bd6ab47cfb96411dcc26ae17e732312b4513f2191c` |
| Lex.CoreInstances | changed | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 38 | 30 | `1a42eddf39c139c658c3cee51f67aa27b5fc43ea112b1e0cbfccabcf2f789ebd` |
| Lex.CorrelatedBenches | changed | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 57 | 52 | `a9c303f63d09fddacfd0b4eeb40c49f7692a5f7f9f777e08a10e0da567276888` |
| Lex.CostBenefit | changed | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 155 | 117 | `0f2f5883ece63b789477b329d2c6d5f1bd63b51a51c059c4fc36d5cd1c01f288` |
| Lex.Courts | changed | m41 | Apple M4 Pro | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 457 | 327 | `9374907137135f62a1fbeaff4f74cc7511914faebcf96ffda81b0f52557821ad` |
| Lex.CourtsChain | changed | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 274 | 163 | `2063bf8ed508ecff96f11a62d449381384fff89b7094226767816b94059726e4` |
| Lex.CourtsGaps | changed | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 82 | 73 | `ee0f55d88c12fb858be370fbc70ce5cade36a386077df4ae3996fb4665bfac9a` |
| Lex.Criminal | changed | m22 | Apple M2 Ultra | PASS | PASS (5.2 s, 0 warnings) | PASS | PASS | 325 | 212 | `6481a191f215975ead3160b30858e13e7c2e393974633f7c1ee678b14894ca8d` |
| Lex.CriminalGaps | changed | m42 | Apple M4 Pro | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 227 | 122 | `c90a11f40e55145f9276d1a722ab6ef297e6c73c37defc5f223f2da52f9d07bb` |
| Lex.CulturalProperty | changed | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 51 | 39 | `9e7e922f8e5f2a257c92d3ee1e3f273b785cbf6d6ecee06ce50b6fc28a2ad36d` |
| Lex.Defences | changed | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 120 | 93 | `cfa622ffa5fbe79ad09c36b0ae81e02318e82bbd6bdb3dbd12e412a4143dda62` |
| Lex.DueProcess | changed | m12 | Apple M1 Max | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 407 | 264 | `76750016c68c19443c788d1fd24fd29a31a1434080351059838ca5bb7f37298f` |
| Lex.Education | changed | m12 | Apple M1 Max | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 255 | 107 | `bab3dafd01780f98ccf903cd75172a861a535cd95ea87d0755c40d6035d51f11` |
| Lex.Employment | changed | m12 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 304 | 144 | `cb478cef063f02a209cc0ecedee650beb8e9052df2669f05a52ed8a5afd949fe` |
| Lex.Environment | changed | m22 | Apple M2 Ultra | PASS | PASS (6.1 s, 0 warnings) | PASS | PASS | 483 | 365 | `fb6d8e29f3598698a60069e23a2cfe81f2094cec11109abd3806a0e1da05c610` |
| Lex.EqualRights | changed | m21 | Apple M2 Ultra | PASS | PASS (5.9 s, 0 warnings) | PASS | PASS | 447 | 254 | `f3e4093d25b6108458794b7bb7e944006a344c085e1d410a728e0a41cc51a783` |
| Lex.EqualizeBound | changed | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 14 | 13 | `71eed29e92f4c7954edd754bc5d7c4b053910f90b01cc6cb517f386eb9d407d7` |
| Lex.Evidence | changed | m21 | Apple M2 Ultra | PASS | PASS (10.8 s, 0 warnings) | PASS | PASS | 377 | 268 | `b15e7e6ae91cf2bb4d2d7425575866371156cc289596dcfd92bbafc95079bb00` |
| Lex.Existence | changed | m22 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 253 | 161 | `301f0c4479bbcfeae7e04c6c388680cbfd33f74adf776b6240b85c8f1aec9aed` |
| Lex.FederalCourts | changed | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 64 | 55 | `1dc4973e2c3b3d561e43870b201a543f2a2de8478746b1ee94d6a065340fc8e1` |
| Lex.Freedom | changed | m21 | Apple M2 Ultra | PASS | PASS (5.1 s, 0 warnings) | PASS | PASS | 300 | 183 | `805802a534bb6ecb820bd12838ca6413b30673825898c8f4b712c881a168b0fd` |
| Lex.HumansOnly | changed | m12 | Apple M1 Max | PASS | PASS (6.8 s, 0 warnings) | PASS | PASS | 157 | 112 | `048053ca9689bd26391f96b3709b46d0630f25d54465d41d5abbd87f19b0507b` |
| Lex.International | changed | m41 | Apple M4 Pro | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 367 | 240 | `6f630549e1fb0db6e7a83b9dc000fe618b7e04ee7753828fd27960dabec31767` |
| Lex.IntlGaps | changed | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 122 | 77 | `8e189bacc2b53b13a824117d9f2cfbea7a5b98964166bb58eeca9cceabf1c0b2` |
| Lex.Lineages | changed | m22 | Apple M2 Ultra | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 220 | 179 | `4351c928aa411ad2e240571fc7e6bfa7aa3a320bea300596deaa92d064a6e1cc` |
| Lex.LongRun | changed | m11 | Apple M1 Max | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 207 | 160 | `00f5532b5ad0ad254e4e6428f2aa48ea93940f24da22176efc35462925aa011f` |
| Lex.MarketGapsII | changed | m21 | Apple M2 Ultra | PASS | PASS (4.6 s, 2 warnings) | PASS | PASS | 23 | 20 | `5ab6f02e5d2aa02cbf6662e9374ea3b55b18495ea66fb82a78396f31d998827a` |
| Lex.Markets | changed | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 207 | 143 | `3a7122a1e1ee6101bf08f3821627c10cce94848f1eb0a12a31069e49420a35ab` |
| Lex.PropertyII | changed | m41 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 142 | 109 | `def5b5272744e14a36722922b5e32aeeb7d881c230aed8167c477e17866ea8f6` |
| Lex.Proportionality | changed | m41 | Apple M4 Pro | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 408 | 323 | `2796a87b953c04ba99ef233f252246018119e1ad2505aed8ef090e61c3fe2320` |
| Lex.RankedRules | changed | m22 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 201 | 101 | `ac5872c5936797baedf419dad604bbc07543e31ba611081c9e2578ab5953243c` |
| Lex.Rectification | changed | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 132 | 94 | `960bc50cfade15a48fad087d4f997ccd4ac267337fe5677141aec3f121c1b7c4` |
| Lex.Remedies | changed | m22 | Apple M2 Ultra | PASS | PASS (6.0 s, 0 warnings) | PASS | PASS | 100 | 71 | `0fadb75ead01ca8c0076450f1510c12e8ad49c8e93bfe247a26c59d825b3b317` |
| Lex.Representation | changed | m21 | Apple M2 Ultra | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 443 | 306 | `d26987da970f81d2f6f2a6dc81ff2f26fe7a39b1396b1a52619bb79ff8b2fdb5` |
| Lex.RetreatRegion | changed | m21 | Apple M2 Ultra | PASS | PASS (6.5 s, 0 warnings) | PASS | PASS | 83 | 60 | `2ae812381d19fe648ce565b632baba80a80e59cc7c70a46121a97a298373701c` |
| Lex.Review4.RestrictedTrial | changed | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 80 | 40 | `08237f2d0c1fec300148f68fe000c09f71a1265426c8bd041636fbef549ff5a1` |
| Lex.Review5 | changed | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 56 | 38 | `b094e5f194ece9f964c4d3c7e3f2544d71ff37066a4898a94fbad812c59de92d` |
| Lex.Sanctions | changed | m21 | Apple M2 Ultra | PASS | PASS (4.6 s, 0 warnings) | PASS | PASS | 228 | 158 | `26e5e9dd49a5c2d9af2f2e7fffa188a8326b2c72078b9e873d19fd700ebb8755` |
| Lex.SharesGain | changed | m12 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 129 | 117 | `7b89198bd65c4d1955930dc81666262a2bebe246c7483b3b341fbe179acb8291` |
| Lex.SocialInsurance | changed | m12 | Apple M1 Max | PASS | PASS (7.0 s, 0 warnings) | PASS | PASS | 416 | 203 | `74415b72bae783142d02641f2bd9763f73c2ddc2aa4357f506c8612549d1bce6` |
| Lex.Space | changed | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 277 | 210 | `6162d9565488fff29a86beda8e75568640ab4ce349235c7dfb27673c9633ba58` |
| Lex.SpecialPart | changed | m21 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 179 | 133 | `42d838a60f532d594ad00dce34b5ed87bd72bea98809149ca87b3205069ede6d` |
| Lex.Speech | changed | m21 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 204 | 124 | `32b10003b31584339f4cce254057d5ea62882f599171249f5a36b4f0f34d7b7d` |
| Lex.StopLoss | changed | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 48 | 37 | `8fd67c4bf273a660722103792ba1bb124b418db664d26f3deafe15609c0e759a` |
| Lex.Subsidiarity | changed | m11 | Apple M1 Max | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 237 | 161 | `73e9de6bcc1899ba6f3075ab6a1e4e8836d0853ee2a03432434ffad683e43fa4` |
| Lex.Suffering | changed | m12 | Apple M1 Max | PASS | PASS (5.2 s, 0 warnings) | PASS | PASS | 283 | 219 | `d3fd02ab87e631a96729c331f5789ba0c08faa2550968533b0be57c7ad47f7d4` |
| Lex.Supermajority | changed | m42 | Apple M4 Pro | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 252 | 211 | `ca8eb46bf107ea9742347f17a483aad4f99be97129515413bda3360d033b0da7` |
| Lex.Tax | changed | m11 | Apple M1 Max | PASS | PASS (16.3 s, 0 warnings) | PASS | PASS | 412 | 298 | `6a886e5c90b77a7f32bdd982d9ca520f2702248e62079c0c00b3622b2b8e319b` |
| Lex.TaxAdmin | changed | m11 | Apple M1 Max | PASS | PASS (4.6 s, 0 warnings) | PASS | PASS | 93 | 76 | `4abd56c5dca65b0f0454aa5c25db19d165a41648ee899cce44f66e5723c84c69` |
| Lex.TaxBases | changed | m41 | Apple M4 Pro | PASS | PASS (7.8 s, 0 warnings) | PASS | PASS | 257 | 209 | `4a735e4ca73a7eb102436f0f6a2a7d60ed5de72956ddd1cd6a9afd3eabda57db` |
| Lex.TaxGaps | changed | m41 | Apple M4 Pro | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 71 | 58 | `f633b18f499a24c714a03a097a753dae431b6d9184bc145d016cf44c0b1578e9` |
| Lex.ThreeActors | changed | m41 | Apple M4 Pro | PASS | PASS (7.3 s, 0 warnings) | PASS | PASS | 436 | 364 | `14c2c6176a2aa56fe68e87b8118f694548632e60c6745a2258ac9f43e3505bc2` |
| Lex.ThreeActorsII | changed | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 302 | 234 | `429962161bd37c961972e5684740a73506a61ec310dfee84bd18a545906f754a` |
| Lex.Transitions | changed | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 103 | 84 | `69ebd387ccc08f53b5b8ff57c37c92dddb7c76bf7795fb99041a021f569114f0` |
| Lex.VeilAnimals | changed | m21 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 72 | 51 | `595e0de7255b4a4fd50f0797f817ea54945be38b64ee14c9ce1e571117b5730f` |
| Lex.WeightedSupermajority | changed | m22 | Apple M2 Ultra | PASS | PASS (6.9 s, 0 warnings) | PASS | PASS | 208 | 162 | `864ec53850036aaa28c80e6f23515dcf4f62c1560c4818a49133fcd3a08610a2` |
| Lex.WeightedVoting | changed | m41 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 341 | 236 | `a855aef38f49fd4c71205887e0c76066e887539d7448fe90ca599e4f836530b4` |
| Lex.WitnessesB | changed | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 96 | 83 | `5cededd4779f9fe9782fd58412667c850102fdd049a580daa4443c1fc745a13e` |
| Lex.Worlds | changed | m22 | Apple M2 Ultra | PASS | PASS (9.6 s, 0 warnings) | PASS | PASS | 751 | 661 | `cfc7734b6ea685ecd72193f1b557cdaa1adb938278587ca914d656b3508cb2da` |

## Release 14

**Verdict: VERIFIED**

- What: 2 added modules, `Lex.RuleResidues` and `Lex.ModelPriors` (the sha256 and git blob of each source are in `verify.json`, under `release_14`). Git tree of `Lex/` in release 14: `b4d8c19ada51082c8864ed06b063f035f20bdf23`.
- The other 257 modules: unchanged from release 13. Comparing the git trees of `Lex/` (release 13 `86e3e096f4a99b4b8c719fa517dd00ef159cc112`, release 14 `b4d8c19ada51082c8864ed06b063f035f20bdf23`), the only difference is the two added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 257 were not re-verified for this release: each module is verified once, and their records above stand.
- Where it comes from: development commit `45cecf06d4b9b9f41c36082c73a4da8df5cb9dc5` (git tree of `Lex/` `cffc9e120ba463ffb2f687628c99041d77ee985c`), which holds 257 modules: every module of release 14 but `Lex.AghionBolton` and `Lex.ModelPriors`. `Lex.RuleResidues` differs from the commit's in one comment only (the header, cleaned as release 1's comments were); with comments and docstrings removed the two are identical. The .olean and .ilean sha256 in `verify.json` are those the runs recorded for the development files. `Lex.ModelPriors` comes from development commit `c190cb73699f1fb7dfad61e8cf12d5c17a2dd482`, which adds that file to the first commit and changes no other; it is released byte for byte.
- The first run: the whole commit, all 257 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). Only `Lex.RuleResidues` is recorded here from it. 2026-12-13 06:18:22 PST to 2026-12-13 06:30:12 PST (12 min wall time), on 6 Macs: m11 (Apple M1 Max, 39 modules), m12 (Apple M1 Max, 42 modules), m21 (Apple M2 Ultra, 43 modules), m22 (Apple M2 Ultra, 43 modules), m41 (Apple M4 Pro, 48 modules), m42 (Apple M4 Pro, 42 modules). `Lex.RuleResidues` ran on m22 (Apple M2 Ultra). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- The second run: `Lex.ModelPriors` and the two modules it imports, `Lex.Basic` and `Lex.ModelCertify`, by the same procedure, 2026-12-13 06:30:39 PST to 2026-12-13 06:31:21 PST, on m22 (Apple M2 Ultra). The two imported modules gave the same .olean sha256 as in the first run. Only `Lex.ModelPriors` is recorded here from it.
- Checks of both runs: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by `Lex.RuleResidues` and `Lex.ModelPriors`: propext, Classical.choice, Quot.sound; no other.
- Warnings: none; each of the two compiled with no warning, no error and no `sorry`.
- Scan of the release 14 tree with `scripts/check_sources.py` (259 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 259): PASS.
- Declarations of `Lex.RuleResidues`: 37 (32 theorem, 5 def), the constants its .olean lists, as the run's audit counted them; of `Lex.ModelPriors`: 35 (28 theorem, 7 def). The first run counted 34717 declarations for the commit's other 256 modules, which with `Lex.AghionBolton`'s 247 (see "Release 2") give release 13's 34964.
- Release 14 in all: 259 modules, 35036 declarations (24906 theorem, 8587 def, 621 ctor, 461 inductive, 461 rec): release 13's totals plus those of the two added modules.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.RuleResidues | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 37 | 32 | `bad03c938ea0fb8de2443b4ee2092e19cbefb29d3da5a64fa5fcfeb01c51ebc5` |
| Lex.ModelPriors | m22 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 35 | 28 | `9c952031fab5d58d876de7f161f02067a88d5b8f0d8623f0dfe7f52652dab408` |

## Release 15

**Verdict: VERIFIED**

- What: 4 added modules, `Lex.FourLimits`, `Lex.KernelChoice`, `Lex.QuorumSize` and `Lex.VeilCheck` (the sha256 and git blob of each source are in `verify.json`, under `release_15`). Git tree of `Lex/` in release 15: `3c82160999722bd7bd8f6cd4ed73efced3d558b4`.
- The other 259 modules: unchanged from release 14. Comparing the git trees of `Lex/` (release 14 `b4d8c19ada51082c8864ed06b063f035f20bdf23`, release 15 `3c82160999722bd7bd8f6cd4ed73efced3d558b4`), the only difference is the four added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Their records above stand.
- Where it comes from: development commit `2b4c22e80c82d21896a86f78eacab741d6416c37` (git tree of `Lex/` `0d8eead510a399e48cd04ffb9181c9efee2a2750`). The four modules are released byte for byte.
- The run: the four modules and the 122 modules they import, directly or indirectly, 126 in all, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). Only the four are recorded here from it. With comments removed, the 122 imported modules are identical to this release's. 2026-12-13 07:21:00 PST to 2026-12-13 07:29:05 PST (8 min wall time), on 6 Macs: m11 (Apple M1 Max, 20 modules), m12 (Apple M1 Max, 19 modules), m21 (Apple M2 Ultra, 20 modules), m22 (Apple M2 Ultra, 27 modules), m41 (Apple M4 Pro, 20 modules), m42 (Apple M4 Pro, 20 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used by the four: Classical.choice, Quot.sound, propext; no other. `veil_decide` computes in the kernel and adds none.
- Warnings: none; each of the four compiled with no warning, no error and no `sorry`.
- Scan of the release 15 tree with `scripts/check_sources.py` (263 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 263): PASS.
- Declarations, the constants each .olean lists, as the run's audit counted them: `Lex.FourLimits` 177 (119 theorem, 55 def, 1 ctor, 1 inductive, 1 rec); `Lex.KernelChoice` 52 (37 theorem, 15 def); `Lex.QuorumSize` 102 (71 theorem, 28 def, 1 ctor, 1 inductive, 1 rec); `Lex.VeilCheck` 41 (29 theorem, 12 def).
- Release 15 in all: 263 modules, 35408 declarations (25162 theorem, 8697 def, 623 ctor, 463 inductive, 463 rec): release 14's totals plus those of the four added modules.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.FourLimits | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 177 | 119 | `8d29b803a72f3a6366d0809478f20cc16d75ece1cf2d1e87566987a3a59b432c` |
| Lex.KernelChoice | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 52 | 37 | `4b4218efdc478c16e0ce14a55d7c1be17a37f2a0467bde533fd648b0ce2c113c` |
| Lex.QuorumSize | m22 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 102 | 71 | `6761c2999ec5b0ad0a5639b6ded4d54cfdb5e6d775ef3faa1259c5aa00c39f59` |
| Lex.VeilCheck | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 41 | 29 | `2085587eb5b839995ee9aa5e00316fbefa91b43ffe4685e145f5acd5143e57e2` |

## Release 16

**Verdict: VERIFIED**

- What: 3 added modules, `Lex.DeterrenceMargin`, `Lex.LongHorizon` and `Lex.Robustness` (the sha256 and git blob of each source are in `verify.json`, under `release_16`). Git tree of `Lex/` in release 16: `932cbc0f063de46e4e66bd540aa7bff25bd5ae7c`.
- The other 263 modules: unchanged from release 15. Comparing the git trees of `Lex/` (release 15 `3c82160999722bd7bd8f6cd4ed73efced3d558b4`, release 16 `932cbc0f063de46e4e66bd540aa7bff25bd5ae7c`), the only difference is the three added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Their records above stand.
- Where it comes from: development commit `6f74dace228ade8b483ddb024a545341aabd3da0` (git tree of `Lex/` `3b9783fcf0c45bc8e9a5c1fe7f69ada76fed5371`). The three modules are released byte for byte.
- The run: the three modules and the 6 modules they import, directly or indirectly, 9 in all, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). Only the three are recorded here from it. With comments removed, the 6 imported modules are identical to this release's. 2026-12-13 07:43:42 PST to 2026-12-13 07:45:42 PST (2 min wall time), on 3 Macs: m11 (Apple M1 Max, 1 modules), m21 (Apple M2 Ultra, 1 modules), m22 (Apple M2 Ultra, 7 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m21 caught, m22 caught.
- Axioms used by the three: Classical.choice, Quot.sound, propext; no other.
- Warnings: none; each of the three compiled with no warning, no error and no `sorry`.
- Scan of the release 16 tree with `scripts/check_sources.py` (266 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 266): PASS.
- Declarations, the constants each .olean lists, as the run's audit counted them: `Lex.DeterrenceMargin` 21 (17 theorem, 4 def); `Lex.LongHorizon` 58 (48 theorem, 10 def); `Lex.Robustness` 23 (20 theorem, 3 def).
- Release 16 in all: 266 modules, 35510 declarations (25247 theorem, 8714 def, 623 ctor, 463 inductive, 463 rec): release 15's totals plus those of the three added modules.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.DeterrenceMargin | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 21 | 17 | `64a902b6e91bd028bc6e3a768cfc2f3d2877def41f2736f981dc6cac65a19ec3` |
| Lex.LongHorizon | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 58 | 48 | `589f7d10248dc3e4f34faa8e876a20aeda2a1b31cbe9b7e77358f06256526950` |
| Lex.Robustness | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 23 | 20 | `85fb4db89701066eb2a4656f2a6fd0a60f9c4c39885ca714a2d666890e2bd9d0` |

## Release 17

**Verdict: VERIFIED**

- What: 2 added modules, `Lex.RecurringMenus` and `Lex.WrongfulConvictions` (the sha256 and git blob of each source are in `verify.json`, under `release_17`). Git tree of `Lex/` in release 17: `ad29fc5a1d308e04779479260c92d25612414fb1`.
- The other 266 modules: unchanged from release 16. Comparing the git trees of `Lex/` (release 16 `932cbc0f063de46e4e66bd540aa7bff25bd5ae7c`, release 17 `ad29fc5a1d308e04779479260c92d25612414fb1`), the only difference is the two added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Their records above stand.
- Where it comes from: development commit `bf4bf583fcc7c01b9ec4312fd3524e67e827ea29` (git tree of `Lex/` `ba3ee02ebccf59c4db7eb442f306c5db13ea2677`). The two modules are released byte for byte.
- The run: the two modules and the 7 modules they import, directly or indirectly, 9 in all, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). Only the two are recorded here from it. With comments removed, the 7 imported modules are identical to this release's. 2026-12-13 08:02:46 PST to 2026-12-13 08:04:30 PST (2 min wall time), on 3 Macs: m11 (Apple M1 Max, 1 modules), m21 (Apple M2 Ultra, 2 modules), m22 (Apple M2 Ultra, 6 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m21 caught, m22 caught.
- Axioms used by the two: Classical.choice, Quot.sound, propext; no other.
- Warnings: none; each of the two compiled with no warning, no error and no `sorry`.
- Scan of the release 17 tree with `scripts/check_sources.py` (268 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 268): PASS.
- Declarations, the constants each .olean lists, as the run's audit counted them: `Lex.RecurringMenus` 10 (10 theorem); `Lex.WrongfulConvictions` 15 (13 theorem, 2 def).
- Release 17 in all: 268 modules, 35535 declarations (25270 theorem, 8716 def, 623 ctor, 463 inductive, 463 rec): release 16's totals plus those of the two added modules.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.RecurringMenus | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 10 | 10 | `999a7293555ff76e09b6e0a87002e8cc2b8622372ab80db5a81ebe8f69c9ae96` |
| Lex.WrongfulConvictions | m21 | Apple M2 Ultra | PASS | PASS (10.8 s, 0 warnings) | PASS | PASS | 15 | 13 | `02f13f6d4a635ccd763c35d375a3f7c8bb552612168fc9b09f51e2bb4f9c2660` |

## Release 18

**Verdict: VERIFIED**

- What: 1 added module, `Lex.ChoicesSettled` (the sha256 and git blob of each source are in `verify.json`, under `release_18`). Git tree of `Lex/` in release 18: `ce7f878e2a1a11ba2cc40b3cecf15865b4de5dac`.
- The other 268 modules: unchanged from release 17. Comparing the git trees of `Lex/` (release 17 `ad29fc5a1d308e04779479260c92d25612414fb1`, release 18 `ce7f878e2a1a11ba2cc40b3cecf15865b4de5dac`), the only difference is the added file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Their records above stand.
- Where it comes from: development commit `b961529d816c18b004d62b0ad4ceab89b6672854` (git tree of `Lex/` `9d1dee917fd8674f906b71dbb19bbc0234724003`). The module is released byte for byte.
- The run: the module and the 126 modules it imports, directly or indirectly, 127 in all, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). Only the added module is recorded here from it. With comments removed, the 126 imported modules are identical to this release's. 2026-12-13 20:43:29 PST to 2026-12-13 20:52:01 PST (9 min wall time), on 6 Macs: m11 (Apple M1 Max, 19 modules), m12 (Apple M1 Max, 19 modules), m21 (Apple M2 Ultra, 21 modules), m22 (Apple M2 Ultra, 28 modules), m41 (Apple M4 Pro, 21 modules), m42 (Apple M4 Pro, 19 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used: Classical.choice, Quot.sound, propext; no other.
- Warnings: none; it compiled with no warning, no error and no `sorry`.
- Scan of the release 18 tree with `scripts/check_sources.py` (269 modules, comments removed; the scanner's controls caught; no import cycle; `audit/Audit.lean` imports all 269): PASS.
- Declarations, the constants each .olean lists, as the run's audit counted them: `Lex.ChoicesSettled` 106 (100 theorem, 6 def).
- Release 18 in all: 269 modules, 35641 declarations (25370 theorem, 8722 def, 623 ctor, 463 inductive, 463 rec): release 17's totals plus those of the added module.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.ChoicesSettled | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 106 | 100 | `bd6f7e069f0e9050b104807fefb8213752053f65ea542a5d8efcaae7f35cc59f` |
