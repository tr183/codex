# Verification of releases 1 to 34

Release 2 adds one module, `Lex.AghionBolton`, verified once on one Mac; the other 118 modules are those of release 1, unchanged, and are not recorded again. Its record is in "Release 2". Release 3 adds fourteen modules, verified each once, on one of six Macs; the 119 modules of release 2 are unchanged and not recorded again. Its record is in "Release 3". Release 4 adds four modules, verified each once, on one of six Macs; the 133 modules of release 3 are unchanged and not recorded again. Its record is in "Release 4". Release 5 adds eight modules, verified each once, on one of six Macs; the 137 modules of release 4 are unchanged and not recorded again. Its record is in "Release 5". Release 6 adds one module, `Lex.RankedRules`, verified once on one Mac; the 145 modules of release 5 are unchanged and not recorded again. Its record is in "Release 6". Release 7 changes comments only in `Lex.RankedRules`, verified once on one Mac; the other 145 modules are unchanged and not recorded again. Its record is in "Release 7". Release 8 adds twenty modules, verified each once, on one of six Macs; the 146 modules of release 7 are unchanged and not recorded again. Its record is in "Release 8". Release 9 adds seventy-four modules and changes the comments of 112, verified each once, on one of six Macs; the other 54 modules of release 8 are unchanged and not recorded again. Its record is in "Release 9". Release 10 adds three modules and changes the docstrings of two, verified each once, on one of six Macs; the other 238 modules of release 9 are unchanged and not recorded again. Its record is in "Release 10". Release 11 adds one module, `Lex.Application`, verified once on one Mac; the 243 modules of release 10 are unchanged and not recorded again. Its record is in "Release 11". Release 12 adds six modules, verified each once, on one of six Macs; the 244 modules of release 11 are unchanged and not recorded again. Its record is in "Release 12". Release 13 changes the core's order of preference, with 73 modules re-proved under it, and adds seven modules, verified each once, on one of six Macs; the other 177 modules of release 12 are unchanged and not recorded again. Its record is in "Release 13". Release 14 adds two modules, `Lex.RuleResidues` and `Lex.ModelPriors`, each verified on one Mac; the 257 modules of release 13 are unchanged and not recorded again. Its record is in "Release 14". Release 15 adds four modules, each verified on one Mac; the 259 modules of release 14 are unchanged. Its record is in "Release 15". Release 16 adds three modules, each verified on one Mac; the 263 modules of release 15 are unchanged. Its record is in "Release 16". Release 17 adds two modules, each verified on one Mac; the 266 modules of release 16 are unchanged. Its record is in "Release 17". Release 18 adds one module, verified on one Mac; the 268 modules of release 17 are unchanged. Its record is in "Release 18". Release 19 replaces the tree with 723 modules, comments removed, verified in one run, each module once, on one of 6 Macs. Its record is in "Release 19"; the later releases have theirs after it. Everything before "Release 2" is the record of release 1.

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
- The other 118 modules: unchanged from release 1. Comparing the git trees of `Lex/` (release 1 `46e32024d4a160462a66359c46acc215d4bebb7b`, release 2 `16ad5cc6d65b251d07d9a005afa5d304a3abc57b`), the only difference is the added `AghionBolton.lean`; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. They are not recorded again: each module is verified once, on one Mac, and their record above stands.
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
- The other 119 modules: unchanged from release 2. Comparing the git trees of `Lex/` (release 2 `16ad5cc6d65b251d07d9a005afa5d304a3abc57b`, release 3 `0917db4bd4881006aac630ad458ac7c8787038e9`), the only differences are the 14 added files; every other blob is identical, as are `lake-manifest.json` and `lean-toolchain`. `lakefile.toml` changes in its `description` only. The 119 are not recorded again here: their records above stand.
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
- The other 133 modules: unchanged from release 3. Comparing the git trees of `Lex/` (release 3 `0917db4bd4881006aac630ad458ac7c8787038e9`, release 4 `3fc55add2eb7a6978c6a47d3bab75f671ebde077`), the only differences are the 4 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 133 are not recorded again here: their records above stand.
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
- The other 137 modules: unchanged from release 4. Comparing the git trees of `Lex/` (release 4 `3fc55add2eb7a6978c6a47d3bab75f671ebde077`, release 5 `22225d240871438d2ca41584fa94bcf0bbad4f31`), the only differences are the 8 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 137 are not recorded again here: their records above stand.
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
- The other 145 modules: unchanged from release 5. Comparing the git trees of `Lex/` (release 5 `22225d240871438d2ca41584fa94bcf0bbad4f31`, release 6 `8993059b22c9948ac141c1f0bd1bb991718eb566`), the only difference is the added file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 145 are not recorded again here: their records above stand.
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
- The other 145 modules: unchanged from release 6. Comparing the git trees of `Lex/` (release 6 `8993059b22c9948ac141c1f0bd1bb991718eb566`, release 7 `a861bfd1492c44a2485c861a72dd8b0b9c40bb45`), the only difference is the changed file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 145 are not recorded again here: their records above stand.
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
- The other 146 modules: unchanged from release 7. Comparing the git trees of `Lex/` (release 7 `a861bfd1492c44a2485c861a72dd8b0b9c40bb45`, release 8 `e9983115c4681ec1daabe7b63963c798373d1298`), the only differences are the 20 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 146 are not recorded again here: their records above stand.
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
- The other 54 modules: unchanged from release 8. Comparing the git trees of `Lex/` (release 8 `e9983115c4681ec1daabe7b63963c798373d1298`, release 9 `70482ca85ec28b1b68460a9714e5e0cbd090a652`), the only differences are the 74 added files and the 112 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 54 are not recorded again here: their records above stand.
- Where they come from: development commit `3bc41acee064bff08b92606706f7afe9a7ca9d3a` (git tree of `Lex/` `f3723e46503fdcdb60dffc8380c9d2137b5f2d8f`), which holds 239 modules: every module of release 9 but `Lex.AghionBolton`. Of the 186 added or changed files, 99 are byte for byte the commit's (same sha256 and git blob as the run below recorded). The other 87 (10 added, 77 changed) differ from the commit's files in comments and docstrings only: their comments are cleaned as release 1's were, and with comments and docstrings removed (the stripper of `scripts/check_sources.py`; blank lines and trailing spaces ignored) they are identical to the commit's. So compared, all 239 modules of the commit are identical to the released files of the same name. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are byte for byte the commit's. The .olean and .ilean sha256 in `verify.json` are those the run recorded for the commit's files; a file whose docstrings differ compiles to an .olean that differs in its docstrings and source positions, not in its declarations.
- The run: the whole commit, all 239 module files, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used; a module started when every Lex module it imports had passed on its own Mac and that Mac's .olean had arrived with the sha256 recorded there). So the run also compiled and checked, each once, the 53 unchanged modules that the commit holds; only the 186 are recorded here as verified for release 9. 2026-12-12 20:23:47 PST to 2026-12-12 20:35:23 PST (11 min wall time), on 6 Macs: m11 (Apple M1 Max, 37 modules), m12 (Apple M1 Max, 41 modules), m21 (Apple M2 Ultra, 36 modules), m22 (Apple M2 Ultra, 40 modules), m41 (Apple M4 Pro, 46 modules), m42 (Apple M4 Pro, 39 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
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
- The other 238 modules: unchanged from release 9. Comparing the git trees of `Lex/` (release 9 `70482ca85ec28b1b68460a9714e5e0cbd090a652`, release 10 `bfd83ab0e24b8e94dd115d377b464549da2389a7`), the only differences are the 3 added files and the 2 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 238 are not recorded again here: their records above stand.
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
- The other 243 modules: unchanged from release 10. Comparing the git trees of `Lex/` (release 10 `bfd83ab0e24b8e94dd115d377b464549da2389a7`, release 11 `df9a4048bd423f0f7587c8904a647df0fc31cc83`), the only difference is the added file; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 243 are not recorded again here: their records above stand.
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
- The other 244 modules: unchanged from release 11. Comparing the git trees of `Lex/` (release 11 `df9a4048bd423f0f7587c8904a647df0fc31cc83`, release 12 `a61fde8a58ac302ebac1a812da65638179a0bd06`), the only differences are the 6 added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 244 are not recorded again here: their records above stand.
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
- The other 177 modules: unchanged from release 12. Comparing the git trees of `Lex/` (release 12 `a61fde8a58ac302ebac1a812da65638179a0bd06`, release 13 `86e3e096f4a99b4b8c719fa517dd00ef159cc112`), the only differences are the 7 added files and the 73 changed ones; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 177 are not recorded again here: their records above stand.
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
- The other 257 modules: unchanged from release 13. Comparing the git trees of `Lex/` (release 13 `86e3e096f4a99b4b8c719fa517dd00ef159cc112`, release 14 `b4d8c19ada51082c8864ed06b063f035f20bdf23`), the only difference is the two added files; every other blob is identical, as are `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. The 257 are not recorded again here: their records above stand.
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

## Release 19

**Verdict: VERIFIED**

- What: the 723 modules of `Lex/` as released in release 19 (git tree of `Lex/`: `dfcaea3369aeca4042ab48d396b62cf3928e0a3f`; the sha256 and git blob of each source are in `verify.json`, under `release_19`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 18. Release 19 replaces the tree of release 18; the records above are those of the earlier trees.
- Where it comes from: the public source commit `75c9abf80d854c90171cd09b24ba653aa80f653c` (git tree of `Lex/` `dfcaea3369aeca4042ab48d396b62cf3928e0a3f`, identical). Every module is released byte for byte as verified.
- The run: every module, each compiled and checked once, on its assigned Mac, by the procedure of release 1 (scan, compile, axiom audit, `leanchecker`, sha256 of the outputs and of every dependency used). 2026-12-15 08:24:41 PST to 2026-12-15 09:10:30 PST (46 min wall time), on 6 Macs: m11 (Apple M1 Max, 86 modules), m12 (Apple M1 Max, 110 modules), m21 (Apple M2 Ultra, 76 modules), m22 (Apple M2 Ultra, 133 modules), m41 (Apple M4 Pro, 156 modules), m42 (Apple M4 Pro, 162 modules). Toolchain: Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release); mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
- Checks of the run: the plan is valid; the run was not interrupted; each module checked exactly once, on its assigned Mac; every step passed for every module (scan, compile, audit, leanchecker, hashes); leanchecker replayed each module's own declarations only; every dependency .olean used has the sha256 its verifier recorded; the Lex imports recorded in each .olean equal those the schedule used; each Mac compiled the commit's own source; every shipped .olean/.ilean arrived with the sha256 its verifier recorded; negative controls caught on every Mac of the run (planted sorry: scan, compile, audit; planted axiom: scan, audit; clean control passed): yes, each.
- Negative controls, per Mac (a planted `sorry` caught by the scan, the compile and the audit; a planted `axiom` caught by the scan and the audit; a clean control passed): m11 caught, m12 caught, m21 caught, m22 caught, m41 caught, m42 caught.
- Axioms used: Classical.choice, Quot.sound, propext; no other.
- Warnings: 1069 Lean warnings in all, reported, not failing; no error and no `sorry`.
- Release 19 in all: 723 modules, 63480 declarations (42460 theorem, 19005 def, 823 ctor, 593 inductive, 593 rec, 6 opaque), as the run's audit counted them.

| Module | Mac | Chip | scan | compile | audit | leanchecker | declarations | theorems | .olean sha256 |
|---|---|---|---|---|---|---|---|---|---|
| Lex.AIGovernance | m12 | Apple M1 Max | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 193 | 169 | `35215c34ea40822aaf266e08bd7f6478aab58ca7b045363882c1868cb23ed4c6` |
| Lex.APBridge | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 2 warnings) | PASS | PASS | 90 | 63 | `e2f6945aedeea7cc80dc60623e44c100cc18be73e908b893a840c70cf591064c` |
| Lex.APBridgeII | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 45 | 33 | `3a17af30731848fdccab7609b06a069678f2228964c50dbca6e3bf6791ed5d34` |
| Lex.APCommonFactor | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 166 | 132 | `6a7a490ff78dca64eab25dadeee61c18bda78287bba04a0f8df56d61a8bb42ea` |
| Lex.APGRows | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 147 | 54 | `d85d798f6ddc1c0ab19bdc4d7e55db5b56124061729e76f64dd8b3769b946e48` |
| Lex.APGRowsCivil | m11 | Apple M1 Max | PASS | PASS (73.5 s, 0 warnings) | PASS | PASS | 332 | 332 | `4fdbc3b66f0d824d94eb08fbb87a6f001490a7551690ab963a53d1cb5c44f76d` |
| Lex.APGRowsConst | m11 | Apple M1 Max | PASS | PASS (93.4 s, 0 warnings) | PASS | PASS | 522 | 522 | `990511d554695835aa5568c22dc4306d1205b7cde141e1ef04e673628e2462ce` |
| Lex.APGRowsCourts | m12 | Apple M1 Max | PASS | PASS (24.9 s, 0 warnings) | PASS | PASS | 120 | 120 | `5712d9b302225b9615493d19900b7a4ba1bea2ef0e8ed8c1df3fac9f12673986` |
| Lex.APGRowsCrim | m12 | Apple M1 Max | PASS | PASS (32.4 s, 0 warnings) | PASS | PASS | 129 | 129 | `a7f578b2af42a29bbc7a72150ad69ab1aea04969e69e71f54b8eb6be724e833b` |
| Lex.APGRowsII | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 29 | 25 | `cdb3233d144e242729d3b498a222a95f24ea76499d2a11692713e93730c8ea37` |
| Lex.APGRowsIIFail | m12 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 42 | 39 | `375b25547438f749fdfbbc53048ab8c483d631c0b4e4da11f2d2245e3b78fd27` |
| Lex.APGRowsIIHyp | m12 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 124 | 106 | `addc6706d9e8bc6df783e1d433c7d099bd586c6d89b99519c6c523cca6b859eb` |
| Lex.APGRowsIIModels | m11 | Apple M1 Max | PASS | PASS (9.9 s, 76 warnings) | PASS | PASS | 171 | 167 | `d559366fa704832489d2cc3e40cc24f48d4de2cecbd03eeaf67708e0d3ba882a` |
| Lex.APGRowsIINature | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 41 | 38 | `915c4be9b61c6429a7785f5793e32e633c2c198043ad0a23ca7caab7f00226a5` |
| Lex.APGRowsIntl | m11 | Apple M1 Max | PASS | PASS (31.4 s, 0 warnings) | PASS | PASS | 153 | 153 | `9e4c9d26ad1a093346f4e98b2f43629ec4129551f2180a1b8925e972127e2ff5` |
| Lex.APGRowsMarket | m12 | Apple M1 Max | PASS | PASS (43.9 s, 0 warnings) | PASS | PASS | 204 | 204 | `0515d9637aaf0176125215e129ef59020e1055c7ab4400388d05ea89a8256a4e` |
| Lex.APGRowsTax | m12 | Apple M1 Max | PASS | PASS (13.8 s, 0 warnings) | PASS | PASS | 75 | 75 | `1935de9f4e4fb6ca4fcadfac2a61c785e54495cd588f1cadbca81fc33586d35b` |
| Lex.AbstractPremises | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 1 warnings) | PASS | PASS | 41 | 33 | `ec8aba9aa4b3ead53575ee92f0126a8afcb13f9b837ab0f83bfeb0ea131c7f58` |
| Lex.Accountability | m11 | Apple M1 Max | PASS | PASS (6.7 s, 0 warnings) | PASS | PASS | 445 | 316 | `af5fee6ae173f3cb73913f52d2f9c8d5f0bb9b4ac287361d09a2c090a335d656` |
| Lex.Adjudication | m11 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 114 | 107 | `78556a0462ef0c250cd70535b2f5fa2286e874c5cb2eca93c25ef1fc6ffdf9c4` |
| Lex.Administration | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 178 | 151 | `b6610a5dee8e0070d916fb5ca8a82d1b13bc28d75b0dc4dc575626d718e396c4` |
| Lex.Admission | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 1 warnings) | PASS | PASS | 37 | 26 | `145c838258ce7f034491ffba74e29536288d514ec3cd4afef55626dbcf7c1da5` |
| Lex.AdmissionPremises | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 1 warnings) | PASS | PASS | 94 | 70 | `eda669fc249c6e99c3af6900fd2a6e87eba52ddaa35dcd1547328511723bd64c` |
| Lex.AdmissionRollout | m21 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 135 | 90 | `2e94f033c4fa96fce69a7137ade7493c4f3b79e3aaab14fff613a5ae12ecbe5b` |
| Lex.AdmissionStatus | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 109 | 75 | `eaffef449e167c7185ccd8b266c6748adad5ea2cee5fa545944353662e2507a8` |
| Lex.AdmissionStatusInst | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 18 | 17 | `8145409f0efe8763d6366726c3b21784e720aea4d38013cf5d40835651c45544` |
| Lex.AdmittedPriors | m12 | Apple M1 Max | PASS | PASS (3.7 s, 6 warnings) | PASS | PASS | 45 | 32 | `8ad396ad32a640744168ae4e197eae2e4c95d90f54fde776133fad5fd6d965ee` |
| Lex.AghionBolton | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 247 | 165 | `d1eac9c9bd28ded1145ff0f5f4623dcdfe8a8b49e8fd8653a5cc79cd08b2684d` |
| Lex.AlikeSwap | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 132 | 87 | `1ed7eb3c371f194e3172b338fcea994c9f4449a2fae52f42151299427258981a` |
| Lex.AlphaRange | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 13 | 11 | `ca924f6afa237b8891a9d39c70b194858515d963ea017d7d3099dc599a62a15b` |
| Lex.AnimalUses | m41 | Apple M4 Pro | PASS | PASS (17.8 s, 0 warnings) | PASS | PASS | 18 | 13 | `9e5c7b69475a1bee1103c7f47d707a2ffc934b654fd0d8217eff69b5b8abac8b` |
| Lex.Animals | m22 | Apple M2 Ultra | PASS | PASS (5.1 s, 0 warnings) | PASS | PASS | 140 | 108 | `be1edc1889de43514fcc44851a15ec32db8a12bbcc764de4f47758a54fd456fd` |
| Lex.AnimalsII | m41 | Apple M4 Pro | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 37 | 26 | `1f8c63b8fde6d2b62f7ba4a61540d14291ba2c40690c2ab86bd5762294208786` |
| Lex.Antitrust | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 159 | 133 | `e790c6fc46db1b0eb2bc986a18f4be12f74b0ded238419f33b0ea1ca55a735c3` |
| Lex.AppealsOscillating | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 88 | 83 | `20926e47ebadd5f84dfe0f8301554c30a8ff6dc4d26132856f4a7804170b0319` |
| Lex.Application | m11 | Apple M1 Max | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 87 | 53 | `9d05e5ef7dd4fb9c6d49a4817885485bc4bd5741a41c3eb902ad6bf4fa3a6611` |
| Lex.ArchIILoose | m12 | Apple M1 Max | PASS | PASS (4.1 s, 2 warnings) | PASS | PASS | 130 | 121 | `914972faf13e8b057c0e42e308e2fe05b0c26abb1dd74758686e00aa4ffa1516` |
| Lex.ArchitectureAxioms | m12 | Apple M1 Max | PASS | PASS (3.7 s, 18 warnings) | PASS | PASS | 61 | 54 | `3ee397dbc269107fa1a532dad2e53d4125c9e52aa76890041c4aeb9d4cb228b6` |
| Lex.ArchitectureW4 | m12 | Apple M1 Max | PASS | PASS (3.8 s, 4 warnings) | PASS | PASS | 26 | 23 | `f2339da4310b4954717009584dcc74c1c46562cc11979df6245d2d841958bf0a` |
| Lex.Arrow | m22 | Apple M2 Ultra | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 210 | 147 | `a6355f520bfde23a6f380d850271e1474c4d167c4f93edd37e6ffbe0646cff53` |
| Lex.ArsenalCap | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 17 | 14 | `c3ae22b35516a85b6ed740b7a0823b75e658b2c36e6cb1f2d84d3fd8981f8a04` |
| Lex.Assemble | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 238 | 103 | `0e8517727cc471ce2513672dcde85c6012627eba4b12c5df408152c9fe655f59` |
| Lex.Associations | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 168 | 95 | `8d4febd3037bfaf4b91f606b6f490504dd36bdf3f47f076b63c8f5754d050232` |
| Lex.Axioms | m22 | Apple M2 Ultra | PASS | PASS (14.9 s, 20 warnings) | PASS | PASS | 1885 | 1123 | `db6b19bb0e62b813327a34ef04d52a5a1ac2f4aaadd860277ba19dd1e5df4364` |
| Lex.BINecessity | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 33 | 14 | `0b4859b8efe8488fd7d4eba73d16e784c7ce967070bd0f00f9b7acbd2bb1b10c` |
| Lex.BIProxy | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 85 | 25 | `dd1a1ed2cd0e4083de7f6fb7504495556ebec856f1c3e21f445108a8c3a0ea65` |
| Lex.BITransplant | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 55 | 17 | `4e38a47569d75cee9e1f57c0671bd9eb380ecd5e8f6f406ae8066ebda1223b2d` |
| Lex.BandsFractions | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 57 | 53 | `6f9350b0ed6b47762a9cf0c78dbffe0665196a78bb63e9c18e5099e6b59bcd1d` |
| Lex.BandsPeriods | m11 | Apple M1 Max | PASS | PASS (3.9 s, 2 warnings) | PASS | PASS | 52 | 46 | `63cde81c57f9dfc2872f68bcb0a5405b2a2ae87d7846de55b6666dad4d68ad5c` |
| Lex.Basic | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 132 | 31 | `7e8529234d29d4fca177eac312eb23015ef0e833803069842f3178d2f8008546` |
| Lex.BasicIncome | m41 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 122 | 100 | `12b8b46b3dedac39080bf502924d31a6004c93f7518a49e5ddc01b1aaf861cf4` |
| Lex.BenchmarkGaps | m42 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 170 | 132 | `f98ef61c69b5fed59ee98b6549cdbd386561fe026d26509d2f2d781051fe7d4c` |
| Lex.BenchmarkGapsII | m42 | Apple M4 Pro | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 146 | 122 | `30c6750b8ffa61c49449bf2b853f667aa5f68bf0d88e38d82e7b1619c0019b1a` |
| Lex.BequestFinite | m41 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 71 | 61 | `938ea68677531a7fc054a654741999dfc5e6812958b4dd04c60e4b6721044529` |
| Lex.BequestJoint | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 67 | 62 | `86862ff1f2cb1dac1842772360b033c8799c7906ff0fe86401a6285fd1455b98` |
| Lex.BodilyIntegrity | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 296 | 111 | `4102c5514306453ec9f6206a2af8458e768fe25a1ff88880d81869f02a01b63e` |
| Lex.BottleneckGuard | m42 | Apple M4 Pro | PASS | PASS (3.9 s, 36 warnings) | PASS | PASS | 112 | 90 | `eccbd610d09da731a2d64c830fe13f2516b3c7b400bc01f38155816939b545f6` |
| Lex.Bottlenecks | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 215 | 184 | `d7b660cb4fc03c854f7446121097098ab6ed3d887ca651ceddf8786832ac35f0` |
| Lex.BoundedRedistributable | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 9 | 8 | `2a760798d54fe34cf040c8c0768e4a04ef12de107e6c0f8434a56cfae22bf2c4` |
| Lex.BoundedRedistributableAudit | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 0 | 0 | `4f37dba1754cb067dc5103c9c1dbc49dfc030918f855771f2c1ac4a12952a502` |
| Lex.BoundedRedistributableModel | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 4 | 4 | `72094a2f0a99d0fe0829963c11042efd98479d84851ae1835088454e939ed5dc` |
| Lex.BoundedTransfers | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 1 warnings) | PASS | PASS | 43 | 40 | `31b72552f2bba06f4772d60f8902b63ebc8670e8d6640fd7b1731dff8293f428` |
| Lex.BoundedTransfersAudit | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 0 | 0 | `37437ce376ea0bbc21e118df0bcce557cc443eaf1e892d95ebdc48afb1a43090` |
| Lex.BoundedTransfersModel | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 101 | 80 | `e8c3e583c6f0b7fc539bdaf3bb82eb5c80ee48ff2686962cc1b11a36a71e1b28` |
| Lex.BranchCopies | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 10 warnings) | PASS | PASS | 16 | 14 | `21b50da57b860cd86edb8e2f0371d3360fb39fe345063c17e46771a797fb7294` |
| Lex.Bridges | m12 | Apple M1 Max | PASS | PASS (9.8 s, 0 warnings) | PASS | PASS | 109 | 74 | `da5bef28a905d3f74729eb8bf93e40f93a04baf7b957114484f68f88af2a0669` |
| Lex.BurdensFunds | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 142 | 101 | `48a1cf0479b3479c3a1e1e3809d285a12b27f2560e009af4bcf421ebf22935d5` |
| Lex.CDNBan | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 19 | 16 | `7ee5e17197a0e41aa6354ac5b60faac87971243a5d07c45abea86a2b70b3a793` |
| Lex.CDNOpen | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 40 | 20 | `4e4cf310825c490dc0368e9ca17c43fb96192a9d9a063604225f9677a985f238` |
| Lex.CDNSC | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 13 | 12 | `325f0effddcca4ccf0f7325321fec6051c140a4455e52003558a89dc119af853` |
| Lex.CareErrors | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 14 warnings) | PASS | PASS | 87 | 73 | `a4846f902988235ae9418dff9c5f7acc3adac3a3124a20492f3495041d214428` |
| Lex.CareErrorsShips | m41 | Apple M4 Pro | PASS | PASS (3.8 s, 6 warnings) | PASS | PASS | 119 | 76 | `ff5e0dce7abf539c2b7298e19904b3f04239732cb4aefa78addc038a3fc13c11` |
| Lex.CareInsured | m22 | Apple M2 Ultra | PASS | PASS (6.2 s, 1 warnings) | PASS | PASS | 77 | 62 | `bc33057076326bb73af89c58ccba24e2814ee63789d62016c81b167890759e05` |
| Lex.CareResponse | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 10 | 9 | `ff13d6c16ee8f91a22dd58b01f1ff9a70ab3a87882d89cbce2984a6e328f3c8c` |
| Lex.CascadeOrder | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 62 | 41 | `c2bb014e2a0c9b4f5c7fc20888867786540bf03c869aa8c9b81571141c6eb03d` |
| Lex.Catastrophe | m12 | Apple M1 Max | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 307 | 217 | `334c2cab7effe56271d2ffcaa77d0013dd174ff07b5dbbc08615473730d5a5f9` |
| Lex.Characterization | m22 | Apple M2 Ultra | PASS | PASS (4.3 s, 16 warnings) | PASS | PASS | 198 | 125 | `24a812cb0869e837f7c3efd89b209cf17f4793e656caa015d4d3312cb0d8d38c` |
| Lex.CharacterizationCore | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 1 warnings) | PASS | PASS | 18 | 15 | `7ab6017718bb7b0d1c3c0881fe626d4137594caa93cd82096d2b18991457d9c2` |
| Lex.Checks | m41 | Apple M4 Pro | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 353 | 235 | `e7b2eb744005fbbcd8397e74db1eb7b1cc1aa558c138cedbe8523e6a9eedd5f5` |
| Lex.ChecksOrder | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 54 | 41 | `a7cbcad7d6be2d34b26b15fccf877718a7b5f38d1a6fcefbba575ade8f96714f` |
| Lex.ChoiceConsistency | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 1 warnings) | PASS | PASS | 125 | 89 | `657b064ce5049725d7b1d56e4eceb2ee5d5cd1b2f14d8d4eb04733fe1e172f60` |
| Lex.ChoiceConsistencyModels | m41 | Apple M4 Pro | PASS | PASS (4.0 s, 20 warnings) | PASS | PASS | 238 | 219 | `151026ab4a756f21c698ff3035230d68e7595dfd2dbe7cd107aaf380e1a449e1` |
| Lex.ChoicesSettled | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 5 warnings) | PASS | PASS | 127 | 118 | `3e428171d61a7efed5529ba38fe127a6009917bd6bb2e03ec735db3b78a6e23b` |
| Lex.ChooserFacts | m22 | Apple M2 Ultra | PASS | PASS (5.2 s, 12 warnings) | PASS | PASS | 71 | 63 | `e7d47ac9cf19744fff310b348f743981aeae7d317d1230888609d96ae75aa4e7` |
| Lex.CivilGaps | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 49 | 29 | `423d155e620356db1d6709adf0a7e221bea2d89f90c4ec613e448e4c47d1c5dc` |
| Lex.CivilGapsII | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 165 | 102 | `78cc8a9e9653cbc3b7cd7d313c2d3bb9cac3991fe4844e520db519c61ffd2a18` |
| Lex.CivilItems | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 6 | 6 | `d0f5e6fcd6494169c8c14ad3ca07829e1a95a37a90736793dd87ae29e482cf64` |
| Lex.Clauses.Civil | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 17 | 11 | `774fc2801ddca02dcb0fd6fd0f59f499c9cf1d3382b641229db902272cf3509d` |
| Lex.Clauses.Civil_1 | m21 | Apple M2 Ultra | PASS | PASS (3.7 s, 4 warnings) | PASS | PASS | 95 | 52 | `283b0d38c41a7b7b3fa6f436a15ba0fd602811cae55cfe75b44a5c81eb7271e6` |
| Lex.Clauses.Civil_10 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 40 | 20 | `d01b3c61a4dbc5c37d5a5f6f91de1ef427897cb1cf8c5cfea4674595da2d52c1` |
| Lex.Clauses.Civil_11 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 1 warnings) | PASS | PASS | 41 | 22 | `be2aeda333b0347c5b383f254ab0a4da5e56a96c27f8881c15a1d5f6858d8be3` |
| Lex.Clauses.Civil_12 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 34 | 17 | `17b57ab5518fe3df792de1f1c6626e763462e0e62503ca28624475304b59c2e3` |
| Lex.Clauses.Civil_2 | m21 | Apple M2 Ultra | PASS | PASS (4.4 s, 6 warnings) | PASS | PASS | 77 | 42 | `204b8a57c3b38869a191ea6bb0ce42075d6de27923889a8854c068f3beafdaff` |
| Lex.Clauses.Civil_3 | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 40 | 22 | `ba070f7c94454997011bfafcbb93d64fad6bedebc38501a7f091162a06c130fc` |
| Lex.Clauses.Civil_4 | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 4 warnings) | PASS | PASS | 238 | 124 | `ccce00cdaa682bfa788639415d9d2c83af433b416a4828f44522affacb809609` |
| Lex.Clauses.Civil_5 | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 224 | 117 | `9d4232ce8d3d5c005b59123b2b154a1af0705f23139dd846184ef1454a9e573c` |
| Lex.Clauses.Civil_6 | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 195 | 98 | `e00c0b31833edc9a4407c5261e9825eafce4e1c090e6511cae86a78ba22ae180` |
| Lex.Clauses.Civil_7 | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 216 | 110 | `c6d901985b2526db973d9550a6ef7a46295e88cdd815631ac72867ba615b74db` |
| Lex.Clauses.Civil_8 | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 71 | 38 | `568880cd67d56d092d759ac79911e37458be233e968f77474345e8f764aee280` |
| Lex.Clauses.Civil_9 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 55 | 28 | `607617914d7e36fe90259b5310aa74b30917b4823b6644045327c87897a94b3d` |
| Lex.Clauses.Const | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 14 | 10 | `8578e89cdf45aaca46ff5157dc1e1e6aa5b07bf01b14ab890d4b22752b381743` |
| Lex.Clauses.Const_1 | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 2 warnings) | PASS | PASS | 69 | 36 | `69f5e18d32ebd2378c9910c1a49317d1162b5db2789a837d76579e68fd3569b3` |
| Lex.Clauses.Const_2 | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 24 | 14 | `71a22ffaef5bd273803b225e7230126dce6cf415b3612b4608e95305b62027e1` |
| Lex.Clauses.Const_20 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 29 | 15 | `b8df50fde0aa9129252eccd266ed8bcb49e2eb4460b2d0ea3f6190874e8df535` |
| Lex.Clauses.Const_21 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 29 | 15 | `4e2543cf3db277cb405af7e171dbdcce1922734aabb61602eaa35de4bd536699` |
| Lex.Clauses.Const_3 | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 1 warnings) | PASS | PASS | 11 | 6 | `b0b7d96170850a4510f5cb94205c9fcc9bae0bbc70959d8b12296833eeced0b0` |
| Lex.Clauses.Const_4 | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 2 warnings) | PASS | PASS | 24 | 16 | `2804ebd7f2298826ec19b09cf8d125b8ad353db1f9e222dffdf73c340f827002` |
| Lex.Clauses.Const_5 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 1 warnings) | PASS | PASS | 46 | 24 | `b65df9e1f9246020c37fc82dbc99caeef3f6742838c98830ac27055a120776c5` |
| Lex.Clauses.Courts | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 25 | 16 | `12f869731bf5439a8058b4a6aa2114172c3ce9e85d8a1e2d3208d143b330e449` |
| Lex.Clauses.Courts_1 | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 74 | 44 | `efb99abfad4afd1e1989692fed26108c74573d976d97025b92bf426164703dcd` |
| Lex.Clauses.Courts_2 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 21 | 12 | `ac69e539bc25487ba0fe2b85b08fdbff1d4193d69bff9cbee29ccb2185dd1f37` |
| Lex.Clauses.Courts_3 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 26 | 15 | `0e5095ad7cee9adb928ef9c689d05d06e0a64dbabf485c17b785343ec2cd91c5` |
| Lex.Clauses.Courts_4 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 30 | 19 | `c5ed63b0d5392996df030e39c678293b95efd8054d1ef0ce4f8b29e41f41c8de` |
| Lex.Clauses.Courts_5 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 25 | 15 | `2771caedb07371c8a504425e0e71fe1df6e81e7ff3656b0401b8ee6654c75a45` |
| Lex.Clauses.Courts_6 | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 41 | 32 | `29d23c74c2cfd3d48e01460f1391fa68b0bfde9e62ea13d7aae9058efd18e9c8` |
| Lex.Clauses.Criminal | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 8 | 5 | `b398b2f320c5d0c37b254812e8e11274eb6d4d34f813a23269e1e5ff4509768a` |
| Lex.Clauses.Criminal_1 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 65 | 35 | `ccc94d7de9c0e5e0731c719242f0d24b0506b7b44ecb0a3928d59a957ba11f36` |
| Lex.Clauses.Criminal_2 | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 47 | 26 | `123a3b16b9180a2876aaa862122ed3752496d510f9bd5f252f982b48faa4c108` |
| Lex.Clauses.Criminal_3 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 23 | 14 | `389d6fd91e90807b1f2feaca0690f3dd4b0ff0852e25ce349192d956a0e53f5b` |
| Lex.Clauses.Criminal_4 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 1 warnings) | PASS | PASS | 18 | 9 | `2ea1f3936c98f3c4909066bed235b6bce5a886858eef4fbd9e361099dc16c661` |
| Lex.Clauses.Criminal_5 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 16 | 10 | `79a1d8501214fe4e515a79d90552afff057799fd09466706cd8570d25978452d` |
| Lex.Clauses.Criminal_6 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 22 | 15 | `f0d2583e89dfb785eb6ff6c8861a58b4b49480b34eaf3c3c0a83aaedf326a2a2` |
| Lex.Clauses.Criminal_7 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 12 | 8 | `54da2e2f569f0b468eb4498d51d2623c14121a4c4665e8e3c8dd012481bd49f3` |
| Lex.Clauses.Criminal_8 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 51 | 29 | `7e4662a4df4c02527b3dfb9fbd75f384d3844ced007d6a9c3f423ae86603011e` |
| Lex.Clauses.Criminal_9 | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 53 | 40 | `bd7c1357fa83167d5a9c7057c78b722613895ea95def4f7fd9202889fdccccea` |
| Lex.Clauses.Intl | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 9 | 6 | `80ad374d5882ae1dd25cf0ea1c7d1bdd2784727c428efb0b9bf8a3bf4903a8f8` |
| Lex.Clauses.Intl_1 | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 45 | 23 | `0b0c426e132894b0e0a8e91bb010ca664850d20c0af476d026426077aee1fa67` |
| Lex.Clauses.Intl_2 | m22 | Apple M2 Ultra | PASS | PASS (39.6 s, 0 warnings) | PASS | PASS | 28 | 15 | `bc47e66e84b626c460941e7a7c41b2b0ccbc12216fbdf6a0e455111c15be0692` |
| Lex.Clauses.Intl_20 | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 83 | 47 | `0c1f34032d24d8ed1af63050ad89910b51a83c526596e13a046bed059f66621c` |
| Lex.Clauses.Intl_21 | m22 | Apple M2 Ultra | PASS | PASS (91.0 s, 0 warnings) | PASS | PASS | 43 | 22 | `b615cd0c616e1e9614ef67a576f7695e49b1dc20c0c18083cc0a9edd2fd20a9f` |
| Lex.Clauses.Intl_22 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 25 | 13 | `254da6936fb4f6df6e334b86dd8042161e62bf143d25c7449a0de091c000f05a` |
| Lex.Clauses.Intl_23 | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 54 | 27 | `d59f02cb4d6c9c06c8aaeaf4712226b1428e02616a44efb2d768b9747bb73a79` |
| Lex.Clauses.Intl_24 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 48 | 24 | `0b17dd33dbab16ab9696d475e77d178c4f1cd84b3b61ae8488933ee6408640f6` |
| Lex.Clauses.Intl_3 | m22 | Apple M2 Ultra | PASS | PASS (6.1 s, 0 warnings) | PASS | PASS | 26 | 15 | `463e128f1c2fe145319445022e884baa45729bcf2fb6a54593416328f0d2079f` |
| Lex.Clauses.Intl_4 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 50 | 25 | `54d596328b4dba26cdd9668b6146a12ad92a52caefc8c8d1b5a216adf7f24f93` |
| Lex.Clauses.Intl_5 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 54 | 28 | `639d3b0c7453c9749965ce4a2a2369e01839f3955d7887a08afb1ccac3a9ced0` |
| Lex.Clauses.Intl_6 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 61 | 31 | `a480690ad3fecfd0f742fd8bc671a36756fdc6d45dff1478c15d5e8bc8326dc7` |
| Lex.Clauses.Market | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 6 | 4 | `b781861b5cafd7cfbf9dde25b5884087654735c4de6ff6d7c2578e898d9cd14f` |
| Lex.Clauses.Market_1 | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 3 warnings) | PASS | PASS | 97 | 57 | `2bba440f8edd0ec3c5280ad2297e09351f83ddf0c32dd0f24446888115cac553` |
| Lex.Clauses.Market_10 | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 38 | 22 | `d3b9109ec4f2bbc469517508722a1a93d7ac45469a3d14e3fa9fa915a1fb6b50` |
| Lex.Clauses.Market_2 | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 37 | 19 | `463673e5dae13d49656b6ffa6a798d2635a67a4b48a616f3dad99001a1d39522` |
| Lex.Clauses.Market_20 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 49 | 27 | `0a9f570bcf82705cc1cc2a5cb9ae0462a26d27472963aa701d3aa1a7045eb5d0` |
| Lex.Clauses.Market_21 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 80 | 43 | `15c1cdad0a5e2b81bc1010025e1c0c73c6bc4d94164c9df056b306ba090fd634` |
| Lex.Clauses.Market_22 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 42 | 21 | `22e046e230bc7f58ba7a31081ab24976bd07edbb7e3566dd5c509989a59e2b13` |
| Lex.Clauses.Market_3 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 20 | 10 | `22a098a0779578639b28897ca52f9b7b6b288b2e44d11739a8ce26ee911a13f1` |
| Lex.Clauses.Market_4 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 14 | 7 | `c05865e423de983febd439ce8082a68841512f44332ba06f7385f1369fdd4b5d` |
| Lex.Clauses.Market_40 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 14 | 7 | `c1d09cad70211613a6da85288a7c4ff7fe785225b194d1766e3c6ce880ee67b8` |
| Lex.Clauses.Market_41 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 24 | 12 | `3591261383df9d8bd0880b89c1ad4e7238201d92d886af0261914d8179e4c699` |
| Lex.Clauses.Market_42 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 24 | 12 | `ce3ea56256c701479e7d435b7d4da697c9e746fe66be895f67c14da92a026941` |
| Lex.Clauses.Market_43 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 4 warnings) | PASS | PASS | 33 | 18 | `627007e394e4850f5539de057c8bfa8ccdbc9da2857ba19fa68629e4617ef633` |
| Lex.Clauses.Market_44 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 25 | 13 | `efbbc58d5815a2ccaadc72c57a189e2c379aa5a7aa0d4b6d503c4d9baebdb34c` |
| Lex.Clauses.Market_5 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 10 | 5 | `205dfbafcc2cf82a9bf38d467c05ce1108b01e5fb4195b9389f3b3dd75ddbd33` |
| Lex.Clauses.Market_6 | m22 | Apple M2 Ultra | PASS | PASS (7.4 s, 4 warnings) | PASS | PASS | 49 | 26 | `e3d6565be676d342f5c18dff127fa541c949b173170a91c9af359450144430df` |
| Lex.Clauses.Market_7 | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 41 | 21 | `aaa25ee974e206acebdbf280d897ca98c5ff3ac85327ef07fed823a0123421e5` |
| Lex.Clauses.Market_8 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 29 | 14 | `dfda6565bd1795b96e1d88e55940f33528e7027bb72e0b8ba9c11b1d8a349912` |
| Lex.Clauses.Market_9 | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 39 | 21 | `dca1228f5f61a87ded8e156c7a248eedd75e920b92a332b1064fcf3426a0d0d9` |
| Lex.Clauses.Qual.Annex_02a | m21 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 457 | 80 | `813232c03137edf78df10895ab93b22e3bf6c0657ee7648a6390b0f708cc7e51` |
| Lex.Clauses.Qual.Annex_02b | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 415 | 70 | `42f6f0f1d1e30c76219090f53c8a7236bbd3e12e81d6551be845b0d70a3be2e5` |
| Lex.Clauses.Qual.Annex_03 | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 438 | 79 | `f1a03eb3a850ae16af91f44815e48a13cc8254933fecb52225081ae061b5b675` |
| Lex.Clauses.Qual.Annex_04a | m21 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 482 | 81 | `261487949107b4bdb00d23326bffdc76e822c7cc17e4a4d52be2bb9546dafc9c` |
| Lex.Clauses.Qual.Annex_04b | m21 | Apple M2 Ultra | PASS | PASS (3.9 s, 1 warnings) | PASS | PASS | 485 | 83 | `3c92e512ba500eb70530cd7fd5cd9fa5f9ff58ae78ba916cb74f64ef81f8a457` |
| Lex.Clauses.Qual.Annex_05 | m21 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 300 | 45 | `af654a57dae4312114ba2ed5a1a31f8b2021b589eead7092d9fe87ecdd264207` |
| Lex.Clauses.Qual.Annex_06a | m21 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 521 | 78 | `cc4daf6400e840eb0ec42b32ab150d981cef57afc3e6608fcdfbdcda53e3874e` |
| Lex.Clauses.Qual.Annex_06b | m21 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 339 | 55 | `55790f8100de0ae40980289d081fc84af60fb269a110aac7418f18f6f3826553` |
| Lex.Clauses.Qual.Annex_07 | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 393 | 58 | `b789da3ac3f5636a1deae65593d742b43507e1ca6b837864facf8cf8c0d70150` |
| Lex.Clauses.Qual.Annex_08 | m21 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 574 | 98 | `2c34a591279b41148dc42d1ad18c3331b080b96202b6d290f7c5a33833f0377d` |
| Lex.Clauses.Qual.Annex_S | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 198 | 39 | `d75a448e2981273b0a1a46b96a7e286ac6b36ab39b412cf8330218c3fc196df9` |
| Lex.Clauses.Qual.Civil_1 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 53 | 29 | `55af386b708aa24f0e46e7706c2e575c5d846fb299feb0ee967f1125daeeed2a` |
| Lex.Clauses.Qual.Civil_2 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 24 | 12 | `98b36e018d72344ddea5f8dfe9a4fb3741314b21014082962faf704035455c15` |
| Lex.Clauses.Qual.Civil_3 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 30 | 17 | `79eb092fdb6e572c2db295bcba087a6c2adee6b78c6888f03684f20d3868d66d` |
| Lex.Clauses.Qual.Civil_4 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 8 | 4 | `87072f8820dc0c04e88fdc02c0474884947669f26e6e062a54d7d614783e12a7` |
| Lex.Clauses.Qual.Civil_5 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 46 | 26 | `5d28bec978ac77f14c4970aec5ca0490eeeb4334c8b24d124ae573e24697d1b7` |
| Lex.Clauses.Qual.Civil_6 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 35 | 18 | `0f171d66f233223628dbbee1fe864a21fb16d6b9e569eec8b640b29dd0a179b8` |
| Lex.Clauses.Qual.Civil_7 | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 13 | 7 | `1faa5c5bb7cece577f0a0a2d3971b64e486677d098f79744a394e146c30c1dbe` |
| Lex.Clauses.Qual.Const_1 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 44 | 22 | `54daadd55fca0b23d8a7760d9539f2a3b2b393e158b0abbbac2208dc27dd7e2e` |
| Lex.Clauses.Qual.Const_10 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 25 | 13 | `d6f0149db534150cf1d5acd946788dcd236cc483a9752f4a9628abab0db7daba` |
| Lex.Clauses.Qual.Const_11 | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 16 | 8 | `53d74f91cfae0229dea284ce2fe070d842a9e4379bb549cc23e09d315cfc4f0c` |
| Lex.Clauses.Qual.Const_12 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 30 | 15 | `279ebe7e100d72e96b1cf5145225426bc475c3cf6cf0381ff5cd2214579189a1` |
| Lex.Clauses.Qual.Const_14 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 43 | 22 | `a3cf01f0aba708406545478449679c547faeaa33e2dbe8bb9f8b3a73d9eb8341` |
| Lex.Clauses.Qual.Const_15 | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 21 | 11 | `053f4372e8ba12e59ded47865785a6f698f0f04d45315ebf87e1857e31234d41` |
| Lex.Clauses.Qual.Const_16 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 37 | 19 | `58e973d78a646d0e4eab83ed8274d6e6a96a35e70c4b41bcee55c5be428f0623` |
| Lex.Clauses.Qual.Const_17 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 52 | 26 | `b131c9ae46f393a24a6af19ad3d093921f261b6bf11932625335387f620d2c44` |
| Lex.Clauses.Qual.Const_18 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 30 | 15 | `cdaa7180b781d5878df43654a7d1924686b6667b8e9b9981792384eba8c01211` |
| Lex.Clauses.Qual.Const_19 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 47 | 25 | `5bf73dc10aa9cf7baa8e53c63e14162f48ddc4b5497009ac5b4075e352d52e86` |
| Lex.Clauses.Qual.Const_2 | m22 | Apple M2 Ultra | PASS | PASS (9.4 s, 0 warnings) | PASS | PASS | 19 | 8 | `7a88b8019b8f036d436709268c50a27059ddfc21d530a383820f15c363b741ee` |
| Lex.Clauses.Qual.Const_3 | m22 | Apple M2 Ultra | PASS | PASS (9.8 s, 0 warnings) | PASS | PASS | 24 | 11 | `efc645d702d9721891dffb00ccbe69f288e39d845e49464cea5dd1a4d58a5a07` |
| Lex.Clauses.Qual.Const_30 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 16 | 8 | `b0834b1a3daf0536997ac635e834154a0148f31d27126c471bc6cd3dd8866e90` |
| Lex.Clauses.Qual.Const_31 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 12 | 6 | `a68a567b54c9010e860271f6dec64924a238e19b94c4d0a984ed4c5d1ec28af4` |
| Lex.Clauses.Qual.Const_32 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 36 | 18 | `351a22e11c3d581d12f5bbc805ae46c47a21ed46479d446de4034f5966e86711` |
| Lex.Clauses.Qual.Const_33 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 30 | 15 | `bc843b7aaca177e2522d1a276cd63cf7077f069e2df63ee0bc08b361d98f3b20` |
| Lex.Clauses.Qual.Const_34 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 28 | 14 | `c2a3312c84749e2bc92a407315e6974eb22dc17d17aa7c237214ae486b27edd6` |
| Lex.Clauses.Qual.Const_35 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 17 | 9 | `b277098e1f0430c7bbdcbbd4967d7a0f97344d0770662b5bcffc0cf0bd8dd0ea` |
| Lex.Clauses.Qual.Const_4 | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 15 | 8 | `87c05919194d992355b3fe1cb82e8ffd956a529bf1f69d8ff0c18e8df06e9425` |
| Lex.Clauses.Qual.Const_5 | m22 | Apple M2 Ultra | PASS | PASS (9.2 s, 0 warnings) | PASS | PASS | 12 | 6 | `0d9419552ead51d295028910f67edea76e5ef7f7517a7dec34b78b3e40d07aaf` |
| Lex.Clauses.Qual.Const_50 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 49 | 25 | `8024c4187b4c6518578d4b45aa6059db09aafdab3339c844004a41c1893ddf11` |
| Lex.Clauses.Qual.Const_51 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 29 | 15 | `9ce63ead30bb59efff57a596037dad3031258140a4e08d5a3be6d7d50a758000` |
| Lex.Clauses.Qual.Const_52 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 50 | 26 | `6da63f958a81c3bdd1ebe977ea5c5c34f80757f412d4c5e7e343e0b00a0da363` |
| Lex.Clauses.Qual.Const_53 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 47 | 25 | `04cad7d133304f2d48fde3607dfd12fc182a95e724fba627f734cd3424033f7a` |
| Lex.Clauses.Qual.Const_54 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 60 | 30 | `a6bf79620943aaca1ddc8defd0da843b74403781884b6c6bd130c312381e0fe2` |
| Lex.Clauses.Qual.Const_6 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 18 | 9 | `6e3eb01ea3b7352d728779bc77ba80310bd5f8ec04010d47c1c38a7f7d19f25a` |
| Lex.Clauses.Qual.Courts_1 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 25 | 14 | `4976f8ff74ab4871c1b93e6c7749356bfbab7d41cccb4e72ecd7c4137117859a` |
| Lex.Clauses.Qual.Courts_2 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 31 | 18 | `ddcdd981bbd0367ef00e291d42a2eefdef295eee707332ecb50d126bdfb0cff6` |
| Lex.Clauses.Qual.Courts_20 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 32 | 16 | `5851d57e07dbfa050be52801a1ce3766e0f0bb051a49f3c2a1e053445f5763f1` |
| Lex.Clauses.Qual.Courts_21 | m21 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 36 | 18 | `2fbe0716fc83fbde2e117d8a0c0ff923387e499141cffc4eb06e3973e1368ca2` |
| Lex.Clauses.Qual.Courts_22 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 22 | 11 | `feae6e9c32f88eb67133cefbeb1ab4c0f4a1cfdcfa0a11a7180247bda9906ece` |
| Lex.Clauses.Qual.Courts_23 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 31 | 16 | `f3447fdc9ba57a4d97134c7103e942ba355bfdbfb758f9b76fdead9893f88e69` |
| Lex.Clauses.Qual.Courts_24 | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 34 | 17 | `2427ffe9fbff93b926dee455dcd23b93cd96dbf54965bd7f0f5406dc4af16aee` |
| Lex.Clauses.Qual.Courts_25 | m21 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 48 | 24 | `b254a35a3482b9675bce67f2fd9120d177f6725332f5b56f9d6c76c9595ed7f1` |
| Lex.Clauses.Qual.Courts_3 | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 40 | 20 | `c4a67679acb240cdec9b76b4db7538f507ef4f9203e0d3ec85b98682f38438d4` |
| Lex.Clauses.Qual.Courts_4 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 44 | 24 | `c21d06086f0f24eb67044a6680e624464de087e0b3540860ced904a168dc5550` |
| Lex.Clauses.Qual.Courts_5 | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 25 | 14 | `4c9bb4bbaefd0b330b8012d3a3fc2d26d0bbd94dc03b5c49b8c1bd5b7e3e5335` |
| Lex.Clauses.Qual.Courts_6 | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 19 | 9 | `23e00ba1ca6a5458ac1775e319585fa8ca79b3f684f2728bb786acc989cafcc0` |
| Lex.Clauses.Qual.Courts_7 | m12 | Apple M1 Max | PASS | PASS (3.5 s, 1 warnings) | PASS | PASS | 16 | 8 | `b46b324ea84d75ee792ca5f8196633473425e14745a35578fd9fefbd5cc223bf` |
| Lex.Clauses.Qual.Courts_8 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 27 | 14 | `6dac2deb2856ac27ca92efe69bf90ac0dbdf542ce891e853ebe6b22c637e88aa` |
| Lex.Clauses.Qual.Courts_9 | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 19 | 10 | `1e26d6e9608a66c83bf60aca0347d5a7c1265a668e92f95f08ad2e968143dcd3` |
| Lex.Clauses.Qual.Criminal_1 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 47 | 25 | `1a55ac1a93108534b46df46ce26b526b23959875ae9648786e18dd105e3d172a` |
| Lex.Clauses.Qual.Criminal_2 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 24 | 12 | `479300142614f496bbc1876290f3ac7b72f51e9dd18644ae08644cc8e94776e4` |
| Lex.Clauses.Qual.Criminal_3 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 30 | 15 | `df09989d232f91dc5744c263a7068d5d67558f6b7028b89402c87a5c1e756cac` |
| Lex.Clauses.Qual.FeaturesAnnex | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 3 | 2 | `a5ca1a260e4b55c15ad0f23e36562ba11c7ae391de5c58756bf28e88d3e87277` |
| Lex.Clauses.Qual.FeaturesCivil | m21 | Apple M2 Ultra | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 5 | 2 | `2d911b95fff2f30143edc857777030a731bf628397d4208fa01ab2d77c3e7f25` |
| Lex.Clauses.Qual.FeaturesConst | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 25 | 10 | `0fd035c65996d5afbca7c4afd490a0488127b3825a229037e84746ea13aa2ae4` |
| Lex.Clauses.Qual.FeaturesConst3 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 3 | 2 | `c30c729fab6e1fff8e9fd60e1111e0bfddc34b40b93ddd24d5f682cefd6c6018` |
| Lex.Clauses.Qual.FeaturesConst4 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 6 | 3 | `88c2ca87b0719246d83649020f5c42f969e421ba74f5ef4e19e28da7ad2df118` |
| Lex.Clauses.Qual.FeaturesCourts | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 10 | 5 | `b41690daf943a4419d3fca5c740926739ec22f624518c7e5107bc303284039ed` |
| Lex.Clauses.Qual.FeaturesCriminal | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 25 | 17 | `ccaebc9237bdcb98416b3c24ee84dec172bf7a5013a8308c8139878aeab0ed7d` |
| Lex.Clauses.Qual.FeaturesMarket | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 5 | 1 | `47c4acfcd520f69ab6f083c80b37437f9c3e47674860499b04d5d51f892800f2` |
| Lex.Clauses.Qual.FeaturesTax | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 6 | 6 | `9fd49eaff8a9bf94aebafa540009db88689e351e189323c1bd2540f07655d9b8` |
| Lex.Clauses.Qual.Intl_1 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 60 | 30 | `6eb98e942e6bda2f2d7e610fc8d75a051c4fb1394ff4ff45e19d39e1826681b1` |
| Lex.Clauses.Qual.Intl_10 | m11 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 25 | 13 | `9d2c8b05b680556ffefa7097d385e1e546d51642ade9b9a9b874714a6092c8e0` |
| Lex.Clauses.Qual.Intl_11 | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 16 | 8 | `d7789bef087ecb822963c662cf6ce18355433b81aa51f1eb65b5fed8209ed1d6` |
| Lex.Clauses.Qual.Intl_12 | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 18 | 9 | `bfa0bd4afc1df674d5f956c96ac3b2306ec980e31164f43225e8376d6a0f3e41` |
| Lex.Clauses.Qual.Intl_13 | m11 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 20 | 10 | `e7785c57c08e035f568205d20f833927a4eb2f363a360264cfc3cb6edf84cf94` |
| Lex.Clauses.Qual.Intl_14 | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 12 | 6 | `f24686287dc7db3f1fe68c14e312454a9e30a19d694b0d213b6465fdde5d1a15` |
| Lex.Clauses.Qual.Intl_2 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 54 | 27 | `7d199f7c6e1325d2d7b20540dd89de5a8049dc1e8333f41add77e354b1725457` |
| Lex.Clauses.Qual.Intl_3 | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 51 | 26 | `46b354b3dcd2f6d2d7799104449246fb5e01483fbd188f1786b8a3c03df92c3a` |
| Lex.Clauses.Qual.Intl_4 | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 57 | 29 | `72148a19351945d99672b2c2e91531ca1838540ea02afe9c25ea7c457b69a18c` |
| Lex.Clauses.Qual.Market_1 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 19 | 10 | `ddb838a278693bcada301b7e81525d50612f55fc1332b29d73e805a67d656350` |
| Lex.Clauses.Qual.Market_10 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 16 | 9 | `55b3b2efd982236390df295cf9b5df6c81c4264a2d7c56c3aa61fa267d6c2486` |
| Lex.Clauses.Qual.Market_11 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 18 | 9 | `234d0c760ed38a7e5dc80d3f5e8ee0e73d375f05613369bcda67d64c586d7121` |
| Lex.Clauses.Qual.Market_12 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 9 | 4 | `58fb10a62f366e0347ee12d0686c6fe9ca26c14e810ffede83dad87d54f4a9b1` |
| Lex.Clauses.Qual.Market_14 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 15 | 8 | `f29777927c5e6e1ad78d05346d9cbbc2d5fa7295fb24c0c9c1959a850b797fd6` |
| Lex.Clauses.Qual.Market_15 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 10 | 5 | `679c9f9dbc33deb9070e142f04d613b6f865becfe92fc1878ee9d620547b7bc0` |
| Lex.Clauses.Qual.Market_16 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 10 | 5 | `2e1809ab46d95418f4f151565469c6133932ed1acd3ca0650c15e3393a79ad78` |
| Lex.Clauses.Qual.Market_17 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 15 | 8 | `8a76c471dd007bd1fb89d2330129ff6edd17b05fd52d87a9ee20978cdb991c1a` |
| Lex.Clauses.Qual.Market_18 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 14 | 7 | `6439809463ceae21b4366c2b96e33749a70814b14f5e41a9265bb3e2b3b57eb4` |
| Lex.Clauses.Qual.Market_19 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 16 | 8 | `e83c1a8207c8a21dcf87bc70d4f19d01061d9a6704e159a59145b5816d010fbe` |
| Lex.Clauses.Qual.Market_2 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 49 | 27 | `716c1c16c9d9feb364d63c3cf2925b4eded4312e6f1b037f158003e595b421d5` |
| Lex.Clauses.Qual.Market_20 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 17 | 8 | `014f79839af12d22a0e0bb3d4a1a728ee52074b421140b0e7053c34c24b60bb8` |
| Lex.Clauses.Qual.Market_21 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 12 | 6 | `b90cdaeb840c90f3b496ee95ff66222a8f7ea3cfc80f4ef31c7e2856709da668` |
| Lex.Clauses.Qual.Market_22 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 21 | 11 | `bf04b688c5db6d3199a5467a470645cc9c6add789fdcb7607756ab7533efc922` |
| Lex.Clauses.Qual.Market_23 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 23 | 12 | `42f526fa654a3cce07bab3f9188b0e365bbcd82b25391cc376fcaa0b776e12e4` |
| Lex.Clauses.Qual.Market_24 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 24 | 12 | `7a2b847941cc3d51c8611073410c627d0820ec3fbfd3d9412b15d8196f53c2fe` |
| Lex.Clauses.Qual.Market_25 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 14 | 7 | `003289e1cdf6925e5732453d3497d92a0d01578d47ab5b4dde256ca716ad32b7` |
| Lex.Clauses.Qual.Market_3 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 20 | 10 | `d7408b15e48cbf52dfefe32f953b6e339cd7d7d49d7412d6c77fcddb22a31aae` |
| Lex.Clauses.Qual.Market_4 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 30 | 16 | `ef84ec076d49a82d44202f21ab511684fdaa8dca7b550c8f823c153dfd02dd6d` |
| Lex.Clauses.Qual.Market_5 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 20 | 10 | `034ddba8e2186cd9061456a88b8881de812a6546d2e8aeb8e346f2b9b2f48dce` |
| Lex.Clauses.Qual.Market_6 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 13 | 7 | `1c211eb0cc8276d2778f4c0bed27e8c36f7d7c1792ae8b21a21253532cdf6647` |
| Lex.Clauses.Qual.Market_7 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 4 | `f866eab5539f94fff7e37d70fb1152042e19f2c9d6f791e3617444d7792b7e81` |
| Lex.Clauses.Qual.Tax_1 | m11 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 20 | 9 | `79bc19b0301d5785347cd4c17bd8c16f60d9a872d36faee366d3575c552aff54` |
| Lex.Clauses.Qual.Tax_2 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 32 | 14 | `46b094234f09ca45652a26aef5d4a7c2e0ab3b1d845082f08453d330f34fe4bd` |
| Lex.Clauses.Qual.Tax_3 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 24 | 11 | `01cb9be1ed931abdf7b427edbfd357316071982d8ca0d580f2cb8786b7a24008` |
| Lex.Clauses.Qual.Tax_4 | m11 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 32 | 11 | `979a550cd613d65f82547c5d5653d9197d9e8b2b51ca6cf1f2439d76cada3c91` |
| Lex.Clauses.Tax | m12 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 43 | 31 | `0122a140e2847bb67790d3ae91e05dc4f9ce29bd93101d4e774b94c61c053357` |
| Lex.Clauses.Tax_1 | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 46 | 30 | `86dfe1144d290d39ddfb93105e4fb3ecd36ab4b1c4f67ab76922723f4d080809` |
| Lex.Clauses.Tax_2 | m11 | Apple M1 Max | PASS | PASS (3.7 s, 2 warnings) | PASS | PASS | 43 | 28 | `8693cfba42d8588f54d15f4efdd560be155be4ee25f7aa7e31e53269079018ac` |
| Lex.Clauses.Tax_3 | m11 | Apple M1 Max | PASS | PASS (3.8 s, 1 warnings) | PASS | PASS | 31 | 20 | `52427e9f869c3463f74e79a60a4474bcf1e4e077bc16219bbaad5eb840f5f969` |
| Lex.Clauses.Tax_4 | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 32 | 17 | `172a727fabd38aff6ee7c22d43120f2f5879df5f77bbe24fe92228760b601568` |
| Lex.CleanLifts | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 13 | 13 | `79d1a17557d8b576f7407070707d81bea9ce9a438630b152bdd425aa4884af7d` |
| Lex.CodexRate | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 68 | 61 | `33b9bae651990cc3908c9bad4ad66f08d6d7abd4bc93ae5fcae423fb861c3723` |
| Lex.CommercialFinance | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 99 | 81 | `907f657cc0a2860380702c4f691e620ba20c5b76dc8fc19595d566d9dec98f4c` |
| Lex.CompelledDonation | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 50 | 26 | `6979f2ce2e677d4ebac287b8fe68fc9eae8c0ddfe575fb64d8f9777f9fc8f80d` |
| Lex.Composition | m12 | Apple M1 Max | PASS | PASS (5.6 s, 10 warnings) | PASS | PASS | 215 | 160 | `f82f27c8980e683c59bc0b4a0d89648ada94beb7c3ea1ca668eab5c8eb4de903` |
| Lex.Concentration | m42 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 233 | 168 | `d2457e0635169ac8290f7c2ab590d16928d11083def64a20ef072141fad15a53` |
| Lex.ConflictOfLaws | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 62 | 57 | `a23e05e91cb0634061133c2b0183df67aeb10191991e6ef2a4717d8f8d9bbc4e` |
| Lex.ConsentDerived | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 32 | 26 | `9f6b7db63658eda73343246bef89edfd63ed1a8cb858ec3ec107b0efb63f0216` |
| Lex.ConstCapacity | m12 | Apple M1 Max | PASS | PASS (3.6 s, 1 warnings) | PASS | PASS | 16 | 11 | `efc45aa32baf14798a02878af07bae75208e9697098a7522e4d440d8705e9bf2` |
| Lex.ConstCreation | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 18 | 16 | `d59ad5d66b0ed913a2e730fccdfcf9b53c1a20482502537305f1e3c703bbd9be` |
| Lex.ConstDraw | m11 | Apple M1 Max | PASS | PASS (3.7 s, 9 warnings) | PASS | PASS | 20 | 11 | `feb6ca460ad4ac7fdd83483eff4ab03cb4c0f1f2cf03857f450dfe9afa8adb66` |
| Lex.ConstFamiliesII | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 12 warnings) | PASS | PASS | 66 | 60 | `3c5330128d50ebd0e9561f3ee03256e3688a7a6ea2c6372e406dd2ae726a3854` |
| Lex.ConstGaps | m11 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 34 | 30 | `dd0c9c5a31eb2cf271f3717a67d69a789006aacac100ca20be71a6cc2a8d2d6a` |
| Lex.ConstGapsII | m11 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 33 | 29 | `2b664c51eccd2ee0d2d360a5af3f184fcac036bc758b7839e0f6eaeefd79b5b0` |
| Lex.ConstGapsIII | m12 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 26 | 17 | `02a7251796b5dba31510ebec29585325670fe33478757fcc2be294886e576014` |
| Lex.ConstLeave | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 10 warnings) | PASS | PASS | 39 | 16 | `5ccbc04b5c9a8b9fd856787808193115b086bdfae1ca09e8fee51275d972c91b` |
| Lex.ConstLevy | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 25 | 10 | `5e252d95a8ca3236ff9bd6a12317c5208eb6854f721f8594b6579c00b633bb98` |
| Lex.ConstPremises | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 122 | 84 | `ad76fde71ebea5819b943408618bebd20f79dade0e15cff43d8c2220242c9e93` |
| Lex.ConstQuota | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 1 warnings) | PASS | PASS | 39 | 36 | `f03c75ae23936cd5c175cb4c17192407807b3b330b190e823c34763214aa7699` |
| Lex.ConstRegimes | m22 | Apple M2 Ultra | PASS | PASS (4.4 s, 4 warnings) | PASS | PASS | 36 | 13 | `97d7aa4d8169b8553f723bbd3e19a3c02dcf378d250a4bf66f1f2f3106afd2a3` |
| Lex.ConstSwitch | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 19 warnings) | PASS | PASS | 63 | 35 | `936810967baa5bd4841a91c7bddb02be993fa7c66721aacabe2c4ca2ac5e7528` |
| Lex.ContinuumExistence | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 31 | 26 | `8d90ec436dcdcfbab102a27a198bbf1d133e01269d3f81bd13b49740530b0afc` |
| Lex.Contracts | m11 | Apple M1 Max | PASS | PASS (5.6 s, 3 warnings) | PASS | PASS | 382 | 201 | `f3ea66f48dd02e0bf81d36341a41af8f1438a9165cc83c879b94a2a0dacf96d1` |
| Lex.ContractsII | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 184 | 121 | `1d00cadeaa10abd998143d2822821459a188704107f71557e06d9ad5a0bc3562` |
| Lex.CopiesPair | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 1 warnings) | PASS | PASS | 176 | 126 | `504a60e0f8b03854f5865c43a9d444639941d8c0e5d473afe4a86401463c3e56` |
| Lex.CoreAPG | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 112 | 88 | `d0259ce17c6654d8fc15968125ef56658e5d384bcfaabee77748b37fefa282ee` |
| Lex.CoreAPGBridge | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 18 | 18 | `fd6a632f8e2a650bb89608ea727a2bbb841050b297798ae8db496ac1b7d221ee` |
| Lex.CoreAPGCases | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 2 warnings) | PASS | PASS | 44 | 40 | `e59c38a0726580d8b60c51128696e6565de41d4b980eb2691a1acde204da389d` |
| Lex.CoreAPGGap | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 17 | 17 | `57504412e13603176b17df7e2cd7d0686a0dc6f974156b8c5835ce064fbf3637` |
| Lex.CoreAPGPorts | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 16 | 15 | `1e271271683071f988906455dc158dbccad0c3a9491bc1cca1803cb24b8dc664` |
| Lex.CoreConsistency | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 3 warnings) | PASS | PASS | 4 | 4 | `872feb54b4287a67346fb09890d7ea77763b1491b51632ed8e88998d8a08aa32` |
| Lex.CoreExtElections | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 5 warnings) | PASS | PASS | 48 | 40 | `7d8dc6e905dafcd3ec4c7d641f7e4f5cc993f92ae0cdc3ef09bd4a490fdeff04` |
| Lex.CoreExtJoint | m41 | Apple M4 Pro | PASS | PASS (6.3 s, 2 warnings) | PASS | PASS | 30 | 25 | `b5838267f34b6450ff3ee76962d3477d9dfdb9edcdb9bf9d6edc921109aa15b6` |
| Lex.CoreExtPopulation | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 10 warnings) | PASS | PASS | 54 | 33 | `f5e70228f0ba968a3e2e299e0931cff331eb32978678ab7503a94e64c3941c07` |
| Lex.CoreExtSilence | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 10 | 8 | `0a9b475b2da265125df67b13f18beb6452c5cf501dba2a055ece3d5ae09f25e1` |
| Lex.CoreExtSites | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 81 | 54 | `48c9ac26511f37032ae5ee034f1950264c14321b79595b3f841fd5ed5bec4607` |
| Lex.CoreExtWeights | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 3 warnings) | PASS | PASS | 23 | 21 | `da218fa0cbb79b712ead25af2b17c085506468a24eb1030bced90faada607d8a` |
| Lex.CoreExtensions | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 0 | 0 | `cc182d1c2a96af73825684057edfc4d0038209b262c0655702b68f6b6a83a1da` |
| Lex.CoreInstances | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 38 | 30 | `6b905e86053caaa547f2760dd15d549e61da4c8377f8ceec3f935cc8d28cd866` |
| Lex.CoreOD | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 1 warnings) | PASS | PASS | 100 | 82 | `977c02be1de10a5335c9fc9466c027a6e3fcd2c5c397de31b396a563b2a9b7a0` |
| Lex.Corporations | m12 | Apple M1 Max | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 267 | 187 | `2e7687dca83109bdd51cb71b6b39b2f7aebc60cb401ea6aef4c6e5b9a40eba0c` |
| Lex.CorporationsII | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 131 | 109 | `e6eeeadabee729f4ec522428ff0667d349cafca2c914ee9590625c1609face36` |
| Lex.CorporationsIII | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 83 | 72 | `ef33dba5da26cd367e19e4ac8a7f3511e0a7d087e5a32595a7f13b0e53a84a24` |
| Lex.CorrelatedBenches | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 57 | 52 | `287e0b8401528d561519fe65d02e6da78ce800946191d7673d23e4936d52f28b` |
| Lex.CostBenefit | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 158 | 120 | `16b4a33e78826a929a5d00d85d5501ce37defccccbe29d2e949f956695c18bb2` |
| Lex.CostlyTransfers | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 56 | 42 | `b87dc49a99fe01147f495a0287cc72f4b44d4fc08ea8607b2101c6f6115f3d81` |
| Lex.CounterCivil | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 57 | 42 | `f319da44581a4e54b9d62c1843367308292f130d39d8a79179def781318113ea` |
| Lex.CounterConst | m11 | Apple M1 Max | PASS | PASS (3.9 s, 16 warnings) | PASS | PASS | 82 | 59 | `67b8455d03dd2dc80866d57b9ec3715d2c92759c264920309704190be0fd44f6` |
| Lex.CounterCourts | m12 | Apple M1 Max | PASS | PASS (3.9 s, 2 warnings) | PASS | PASS | 55 | 46 | `bd0f01da5370db11d179a48e3c384cfb5fd3afb82432b1c7e69818610bafd432` |
| Lex.CounterCriminal | m12 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 8 | 7 | `487df24cc2579fb63c12fe5256c019b74444ad4c8a3ea31290ab5264600b7369` |
| Lex.CounterIntl | m42 | Apple M4 Pro | PASS | PASS (23.1 s, 0 warnings) | PASS | PASS | 14 | 9 | `4b85a0eeb3997ea72fd52fa838088d1a1d1375378b2be8ed1f2aadd901482576` |
| Lex.CounterMarket | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 45 | 37 | `8bded18c5b0229a896a2f644c3301321b74824641650282240099653247826af` |
| Lex.CounterTax | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 13 | 11 | `ace83a59e4d51d34a22b26bbbbd5dc28054faefa3be620a298b147bda6c590a4` |
| Lex.Courts | m41 | Apple M4 Pro | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 448 | 318 | `ac4a15206b48851462d1b211b8fc797c7d58a65214835967510c3f9aec5235e3` |
| Lex.CourtsChain | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 273 | 162 | `7758d79ddd59e23e59b0af48dafcc6068b2e41af773431d84b8ab1dbc254423a` |
| Lex.CourtsGaps | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 84 | 75 | `c2e09d39ed4196a3d2c342e141644f2ae4c3f5753da4e8d9f370891e20aa12e2` |
| Lex.CourtsItems | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 15 | 12 | `deda5a13d7e26d99917164f5bbb55b7bad246b6cbd3fc4cf22f63db004d259cf` |
| Lex.Criminal | m22 | Apple M2 Ultra | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 325 | 212 | `3b58630b693bbfa728d1a67319341d729e1fd4dc1bd0e2f8f4e2afd99daaf18e` |
| Lex.CriminalGaps | m42 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 227 | 122 | `106da31943fa400f1d65de8a4dfec0515dcb9954f42cf7e140480c14e992b2d7` |
| Lex.CriminalGeneral | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 352 | 210 | `4cbf4683ab1e72b61e6ff1ea5102638290f97ebe0c9034c3244367931aeef947` |
| Lex.CriminalProcedure | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 1 warnings) | PASS | PASS | 198 | 160 | `c0204fb379175c162cc5f6b617ac270977046086480e91f674a45818c6cc6d88` |
| Lex.CriticalLevelZ | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 12 | 11 | `154fb0a12a71bce26d6f8aefdbf5fce79641dc86a93e7f60382ddd274e2965a8` |
| Lex.CulturalProperty | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 53 | 41 | `6b858fcb8820bb36275f9d164af86e164ad03e9a714f32d514ff47eda839f774` |
| Lex.Cyberspace | m22 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 223 | 141 | `7329affd527552e81f676d3409422d2188408a15896b079ee6e3d7d96365e33c` |
| Lex.Defence | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 84 | 68 | `d5ffb2c6dc7723f66eecabf12bbffebe41b31bf29cc4dc2065dc1b096462b251` |
| Lex.Defences | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 8 warnings) | PASS | PASS | 120 | 93 | `8a8d550fa9e74050f2e062bdd2c9040c9dee7437dbba453d20f2501a6e0c4377` |
| Lex.DegradingTransfer | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 22 | 10 | `ec7d90a7a19cbe432f306a87b8f1026ecc22c67b7cbfdc47ea4a8784c8b63a98` |
| Lex.Derived | m12 | Apple M1 Max | PASS | PASS (3.9 s, 2 warnings) | PASS | PASS | 373 | 359 | `765e6c68a63170d0accb4274567c99d9f078483b3c6b7a02af69ddb1c78125e0` |
| Lex.DerivedCivil | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 41 | 36 | `91bc985dbbdbac1af1ee5599e8637cee70421f807c49f55ac3deffe8418c87dc` |
| Lex.DerivedCivilII | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 10 | 10 | `5dab50c82bb44636b64db9a7242a75bc47a007f5c1804aa268885f471b795d9f` |
| Lex.DerivedConstCourts | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 119 | 75 | `1f39305cc2c43acd16f9e920e48886a926466bd97157011512782ba3c469db16` |
| Lex.DerivedRMXI | m12 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 26 | 26 | `2af82697f05da531f46420e19fdba030504435d8274e366a3afbd4b45ef68c81` |
| Lex.DerivedRMXII | m12 | Apple M1 Max | PASS | PASS (8.3 s, 0 warnings) | PASS | PASS | 70 | 47 | `ba76a25b42f3b1517b2b78bef4dab4ee2b9bde0798308df4883753be00b62ba4` |
| Lex.DerivedResidues | m11 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 56 | 50 | `9bba221b84039420f5db33ac7e9a3516b15970a1856bbafab43684ff504b7e49` |
| Lex.DeterrenceMargin | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 21 | 17 | `7e6d74f67b0103da000b0c27f97d6e7e0dfc05b15ddd7c91c6b25ec5c2c0f7b2` |
| Lex.DoubleDistortion | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 96 | 53 | `60f5a81d454922991fc57538a9bb4680a718fb6d3846f90245da20a854d1c623` |
| Lex.DreadSym | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 11 | 10 | `b3cb231eb357956a2504793cbb0e71f89eabf0c9048b437f53f5f5b122251f90` |
| Lex.DueProcess | m12 | Apple M1 Max | PASS | PASS (5.4 s, 1 warnings) | PASS | PASS | 407 | 264 | `6b882a26b34cc54b43b80da1d2d7c35e47288b6581a2a59950147ef4eaf8539e` |
| Lex.Education | m12 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 255 | 107 | `6d034a05ed1e6ae7f0bdb890fbb524a19a9da4c13bfc516b7505440b59d593e6` |
| Lex.EducationII | m11 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 66 | 52 | `5e736907e4f6a6441409eb26bf89d21cc4dd938d435ac77a5b0cf5220d170bd3` |
| Lex.Elections | m11 | Apple M1 Max | PASS | PASS (6.4 s, 0 warnings) | PASS | PASS | 420 | 289 | `8c925bf32fd2af96835b36f5140ecb6ff8f696fffaf786cc2bacd1960c260a46` |
| Lex.Employment | m12 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 315 | 155 | `b68a45d55033c1be213a32e74265b0ed0646e45a87690184e26e8738da8ad657` |
| Lex.Environment | m22 | Apple M2 Ultra | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 453 | 336 | `87894fb3add7f337ad3665379ff6c336b937a26bbefcf70d6800443e3b4c3be5` |
| Lex.EpsMeasure | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 29 | 27 | `b507d759e5923b77f8d0810d99a417ed3a712b5eaea2e5a8b5cc4d6868080061` |
| Lex.EqualRights | m11 | Apple M1 Max | PASS | PASS (6.6 s, 1 warnings) | PASS | PASS | 442 | 249 | `25f1885b1a8b0dfe5c59a20aa425de97d55bc5960cd24951e7dd50574ea2a4f7` |
| Lex.EqualRightsAPG | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 4 warnings) | PASS | PASS | 4 | 4 | `a7fa1cf10ab111a015d2f41beb28b9da9fa1dba0552354fa7f43c3ee1ffc8280` |
| Lex.EqualityII | m11 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 234 | 101 | `734ec02733f51d5c000a5acaeb333ac28818ee184d62dfcb5947b3ce0768b952` |
| Lex.EqualizeBound | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 14 | 13 | `553e74730c6e8efac4060d104ae3d9dfb34180fa682219f16692f6741204b308` |
| Lex.Evidence | m41 | Apple M4 Pro | PASS | PASS (7.8 s, 0 warnings) | PASS | PASS | 376 | 267 | `5bb0adf121007f57e7ef518505ecbf91f103d74ced470eb6cc912c190c44aaa4` |
| Lex.EvidenceBreakpoint | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 57 | 44 | `5a1383ee64feaf70d3be28b0d00f5b3630b144087dd5a0672b5ffb0fa03d5abe` |
| Lex.Existence | m22 | Apple M2 Ultra | PASS | PASS (4.6 s, 0 warnings) | PASS | PASS | 247 | 155 | `b5662c526e9e3a5584d70bbee3a81d9b3837913d20a886dd8c6691d4b3aa85dc` |
| Lex.ExportRenewal | m11 | Apple M1 Max | PASS | PASS (4.9 s, 0 warnings) | PASS | PASS | 62 | 39 | `b5606cb36c6f7780754f1cca26e5cbf2f31ea249a58d8d5bae871b29572be74b` |
| Lex.FVKappa | m21 | Apple M2 Ultra | PASS | PASS (15.9 s, 0 warnings) | PASS | PASS | 69 | 57 | `58d956c40f93959b2e5052ef7c3a2a698d91117123a47d905d7df106580d41d9` |
| Lex.Family | m11 | Apple M1 Max | PASS | PASS (6.0 s, 0 warnings) | PASS | PASS | 250 | 141 | `081b189510b10f17b18ebe235a4b5c410bb9cb12650d3a411f1a2d9fb511b680` |
| Lex.FederalCourts | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 64 | 55 | `3a41e8e8e6bd7dcd8a1345b0efa02113fbf4b14eddc5c16d9158799cc41f4cc0` |
| Lex.Finance | m12 | Apple M1 Max | PASS | PASS (7.6 s, 1 warnings) | PASS | PASS | 504 | 302 | `92fca4627b83a27dbeb9d3ae4ba5b714ca7ee39c76f7e2d2ab699d7ed7647551` |
| Lex.FiscalFixedPoint | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 36 | 28 | `5f8d5c7160e1eed146784e321492e89ad7e68ccd0199f896b7d44a9607b72430` |
| Lex.ForceDefence | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 43 | 30 | `0e8c431b4eb87e5b4d6d1a441348f10a34aeee6c6136d8dcb1f63bb5c2ec4d7d` |
| Lex.FoundationAxioms | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 29 | 24 | `2d5ae59a94d2ddaff54dda6a64c227f659f12e1a965e6eb96cc1c4070e4cdef3` |
| Lex.FoundationAxioms2 | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 135 | 106 | `a649d345c855a2177943358c84fc8c15e594521d3e6b4f5b5e4d3369ed33aa05` |
| Lex.FoundationsGaps | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 13 | 13 | `830e2612bfca67633c5e366276f6cbd2d6b289e8836d81e1069a7584c7b2b376` |
| Lex.FoundationsThree | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 71 | 51 | `b0d23318d07bad5c2b866a44ac5f749d877c190d9c6a8c8149589a31bc905eb0` |
| Lex.FourLimits | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 173 | 115 | `f15a528531cc00501a795b75270bd2b82aa2d4494375a6ce83a16b7ce5b2d652` |
| Lex.Freedom | m41 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 284 | 167 | `c8326038270888f77a5feea6d32dcf54e8043cb2607f6695e73164a982f0ce99` |
| Lex.General.Cascade | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 22 | 21 | `d2ba25dfa7ee253b3ddae9a0612c18b911003b38adee1277b3fe23392e3d5ea7` |
| Lex.General.CostlyCover | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 3 warnings) | PASS | PASS | 35 | 31 | `f4cac4486c148666eb320fbba8f98158623f7a16485153b5b248fb933c1e6b50` |
| Lex.General.Shared | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 11 | 11 | `fd66a1424571af118fa0c05e6dd442166cdde0b37dd6f5d1b6203ddca9ff0569` |
| Lex.General.Thresholds | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 8 | 8 | `87171f11d6d509793184fbd8c9bb8d1fa8fa0f740b12f1335ae4196bc5b95891` |
| Lex.GeneralII | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 29 | 21 | `f26eae33cef156eac14f85ed38414d78fb464e1d3f6c830b889d1cd25e8b6b64` |
| Lex.GeneralTheorems | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 104 | 86 | `dce2e078a1ed45bbc53fb155d7ed59c1c33edd3f84b726f9da9ed54cc4eb5646` |
| Lex.GlobalGoods | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 205 | 100 | `d7b1a875825ef2ad5a0fd2d681f11fde8ad11784ccf2cd71e32091910b3898e4` |
| Lex.GradedCascade | m11 | Apple M1 Max | PASS | PASS (3.8 s, 10 warnings) | PASS | PASS | 81 | 57 | `f514de40e70c37469b8524ff665048862ac2fcf610a705f9cfd909bfa126a890` |
| Lex.GradedCascadeModels | m11 | Apple M1 Max | PASS | PASS (5.1 s, 54 warnings) | PASS | PASS | 171 | 163 | `573a9479b17315bdb3e4d439f63ac825ac871abcf1800eb7df8d847c187486c6` |
| Lex.Health | m22 | Apple M2 Ultra | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 186 | 94 | `9aea478aad24f7a129e5de923b57b225573c752edf430a15b3a0d4f8867d6ada` |
| Lex.HumanOnlyVeil | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 62 | 38 | `c5e10efaa63a64c84f8d50472a4baae709e75d8916b63c11798a17db2a317e3f` |
| Lex.HumanRights | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 132 | 89 | `41cea417b1ad1e85c6bf34e47c641d21ad9c61201b5880f234fd63673855b908` |
| Lex.HumaneLots | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 32 | 26 | `fd88b9fed90190de41b938694d75f4a029d9a6531830bb0a42858c525741d107` |
| Lex.HumansOnly | m12 | Apple M1 Max | PASS | PASS (6.8 s, 2 warnings) | PASS | PASS | 157 | 114 | `8ac55de82d8121a749b33be8abdf3926075be7a1b82048994f10101a297b0fc7` |
| Lex.HybridRisk | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 132 | 91 | `eaacefd1f3d73c29fabd6d4fa2716d02113e0cd9080e1946ccf1ff756d64b2dc` |
| Lex.IP | m11 | Apple M1 Max | PASS | PASS (52.0 s, 0 warnings) | PASS | PASS | 416 | 304 | `81057e649c05ee2d9bcc53545ed5c8f7afb72026b0b8acaf2932b64928da53c5` |
| Lex.IPII | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 188 | 127 | `6cfff574f23a1caf18ea6e02f0b0cac1f34bba5e3b470727e6fc41c3d9719168` |
| Lex.Immigration | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 69 | 56 | `13f760d2e5a9ec89dd59b8f6c6d1bf1b10ad5aed98c9c0107d526e59e6550295` |
| Lex.Insolvency | m12 | Apple M1 Max | PASS | PASS (4.5 s, 2 warnings) | PASS | PASS | 222 | 166 | `139482649981c6ccedbdc48d03265d98baf29973933409c1c6c861f4f7bc5016` |
| Lex.Inst.ChecksIncidence | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 32 | 24 | `f29cb97cf389d0302ef768a51f1731b30e3c55ed1ef0dfe15b55600577c819ae` |
| Lex.Inst.ExplicitChances | m22 | Apple M2 Ultra | PASS | PASS (9.5 s, 0 warnings) | PASS | PASS | 36 | 35 | `728fdc82fc9e89cc138f04a43ec30698180bac165268175be43cfd8460c82721` |
| Lex.Inst.Horizon | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 42 | 39 | `a2bf20929ed56b735746054619cd0068b137e735eda8e021e519cf107b13363b` |
| Lex.Inst.QuotaBand | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 2 warnings) | PASS | PASS | 99 | 79 | `1d24492175dd600c067d779d7b722fa93a37dae2664d2d1e9cae36ae14f45e76` |
| Lex.Inst.Removal | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 73 | 50 | `54bdba35052454b533b8cdbd6e0056d7915f9a1a707450137fde14730590d0af` |
| Lex.Inst.RenewalGen | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 10 | 10 | `7308c6cf1bbc3b487eb454afc893d101baa9edede9b525d05e79cff42c62d754` |
| Lex.Inst.Restriction | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 33 | 30 | `cb9c049036917693e579a0b5c8eca415c9e79f68014b05ee0087c8fdd0c3a694` |
| Lex.Insurance | m12 | Apple M1 Max | PASS | PASS (5.9 s, 0 warnings) | PASS | PASS | 282 | 146 | `f6e39128fcc88c86fbc01e30eca7c5fe35c42a98f3299a8fb341ed6640b3c0f1` |
| Lex.Intermediaries | m11 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 123 | 101 | `8a79ec963b2b3ebab3e66e7c4012efd5047c715c0668b2e9f824238d0c3c4402` |
| Lex.International | m41 | Apple M4 Pro | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 351 | 224 | `2f825cfc0f0a398813eda8445c998ed30611b6afc39f794fb1911cb5c89d8f17` |
| Lex.Interpretation | m11 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 54 | 51 | `98b2503044726e953e541de7e75bdf9d41eae7a586d81f081f6839af6f1a9222` |
| Lex.IntlGaps | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 122 | 77 | `6bd180d003ade6f63759ae16806fd767b829bb988dbcdb769bc78726554088a7` |
| Lex.IntlGaps2 | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 23 | 21 | `af5cba7941389d924b4d6a038191ceb66fd7edd1e6bcb68a8f9903498eea3e9b` |
| Lex.IntlItems | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 12 | 11 | `0030e2b48015693879bc1f78a97b1838b96ece3daa25d975f06b57b8de75e47e` |
| Lex.Joint | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 391 | 328 | `7cba4d105659a0f8e0438692c6270fde8a2ab818c4f51833179b81fda6a478ee` |
| Lex.JointAll | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 10 warnings) | PASS | PASS | 16 | 15 | `f7af8b6e32244470b47d8fb76888ca54b68e47c22b53d47e7dfc8cdadbbabc66` |
| Lex.JointAllBound | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 1 warnings) | PASS | PASS | 12 | 6 | `6a52f5b129df77792296b4418f793099c0bb9d9553c75dd2a3cbaafd5a1ae2dd` |
| Lex.JointAllII | m12 | Apple M1 Max | PASS | PASS (3.9 s, 3 warnings) | PASS | PASS | 50 | 43 | `882a0f186a771131061f28fa05e781946578391d0d4a99fb84fb701c95a2993e` |
| Lex.JointAllIIAudit | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 0 | 0 | `e57ee2633f3d17b7d3589e40be33812103e55257ca27554aecf9c88bafdd1546` |
| Lex.JointAllIIBound | m12 | Apple M1 Max | PASS | PASS (3.9 s, 10 warnings) | PASS | PASS | 9 | 8 | `c1b03c1b9a4150709fe1e705148f209be5666564aa35d43737993b7b1f7ede6e` |
| Lex.JointAllIICore | m12 | Apple M1 Max | PASS | PASS (4.0 s, 17 warnings) | PASS | PASS | 87 | 78 | `2df8683967dc3c4622eace7f43ede519f4549744cbcf6634724a1fc017f7791a` |
| Lex.JointAllIIMore | m12 | Apple M1 Max | PASS | PASS (3.9 s, 12 warnings) | PASS | PASS | 75 | 72 | `8da029441bb77f85cdab492beea3477f94495483897a90ef78d0e4705d360237` |
| Lex.JointAllIISociety | m12 | Apple M1 Max | PASS | PASS (5.9 s, 11 warnings) | PASS | PASS | 97 | 73 | `c69ddc39894617cf015dc588c167529d40e8baac0d511c3c7c21f0b3deb33a58` |
| Lex.JointCrimeCourts | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 43 | 38 | `b0132781b1a84c0468de3928c5c23ea00ae66102c837e7642949ad6f859e8992` |
| Lex.JointInsuranceLiability | m21 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 36 | 27 | `5d4c0f5dcf10739766e4ec48d4acf61802acbad32fd1ec8235456b66dc081f9e` |
| Lex.JointSociety | m41 | Apple M4 Pro | PASS | PASS (5.5 s, 59 warnings) | PASS | PASS | 394 | 303 | `6df49c90004a477d9cd25243cc775ea5f6127b2abc556165fa74146723c5c690` |
| Lex.JointTaxLabour | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 39 | 34 | `b6459edcf9322208ca12a841f21fe4600f2f114579eca3aa987e0c7779f608fb` |
| Lex.JointWitness | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 2 warnings) | PASS | PASS | 265 | 174 | `20c5b74a762ec0e5217ac7f362c2c0286a53b7106995bf353f139a75b398f9f7` |
| Lex.JointWitnessII | m22 | Apple M2 Ultra | PASS | PASS (5.1 s, 10 warnings) | PASS | PASS | 278 | 242 | `2c78ea9300a9c76ef7b1873231ab000e64e7db763e10183807d223f9e53132e4` |
| Lex.JointWitnessIII | m12 | Apple M1 Max | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 177 | 148 | `7c80101ae6ad0b0995f67d70189cf71aaeecdfd11b5f5179120b26f739c12806` |
| Lex.JointWitnessIV | m12 | Apple M1 Max | PASS | PASS (15.2 s, 0 warnings) | PASS | PASS | 136 | 111 | `af648b956228167d4d28b49be29722f724a19a377c3da45fe87e2e78a074c2ff` |
| Lex.JointWitnessV | m12 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 140 | 106 | `78eb4e3e717ef9dbc66cb0e6714de1d353d79a62390b89f62a65ac3e1412c7d0` |
| Lex.JointWitnessVI | m41 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 289 | 220 | `ecb095f0ceb4d4f6a5fdbb39fc207fe792ccad71c8e4fbaddee561796caed6a0` |
| Lex.Jurisdiction | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 16 | 15 | `946aeae52cb0b0b09cd43b367cbb26e2a2d7181a196d72b89db6c8443708c195` |
| Lex.K56Liberty | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 1 warnings) | PASS | PASS | 61 | 55 | `435fac73c1885ed2d2c6a18c8e9d33baeb626064deaa19d480607c88613b1b9b` |
| Lex.KernelChoice | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 52 | 37 | `ed46e050628f3f518ab2ca7e5d29be08e781ff2810e26960e55f0493c99c01bd` |
| Lex.KillingRegime | m12 | Apple M1 Max | PASS | PASS (5.5 s, 2 warnings) | PASS | PASS | 88 | 58 | `186ba7402fd76008eddee2d0b0a3b6a5096d4a9d55b6293cf50393fe7b04aec7` |
| Lex.LambdaDerived | m11 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 171 | 83 | `af11793889e76bcdbc952ba77c45ab49577d8b544d56e9f04f3476b4fb7ef9bd` |
| Lex.LambdaRatios | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 64 | 53 | `582d73b835f62f579d8807b4e5b8882458df3068b82056dc2e7dcc632331d330` |
| Lex.LambdaRatiosII | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 29 | 28 | `a9f9692ac82c0ed9c79d45fb70ecda9d73aa1d81eab6969e34c052e435e59849` |
| Lex.LambdaRatiosIII | m42 | Apple M4 Pro | PASS | PASS (4.5 s, 2 warnings) | PASS | PASS | 96 | 84 | `7a80f6e44534843818914d0d51b168c9f9a63c86f8185478dc1ff999561bf00e` |
| Lex.LambdaRatiosX8 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 9 | 9 | `499c46c254da0f8b29fa054bf4770fd48aee6ee5725a6373c348163ad35842b1` |
| Lex.LambdaSize | m12 | Apple M1 Max | PASS | PASS (25.8 s, 0 warnings) | PASS | PASS | 127 | 113 | `34dcb5a96781e26e9733cc6a1bd80bdbab085254d52fc957617f558fec5b70db` |
| Lex.LambdaTC | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 53 | 30 | `7713e2dbeebf637b5f65bd1ac59e0dd5c45bb443232600712c313f5123f7e19b` |
| Lex.Leftovers | m12 | Apple M1 Max | PASS | PASS (4.2 s, 53 warnings) | PASS | PASS | 51 | 37 | `f24e29a1dad56457d99c0276645afd500bfe0420ce1ec87325eb594ce1648e5b` |
| Lex.LiabilityPayer | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 7 warnings) | PASS | PASS | 57 | 55 | `b0a28cb24e6e1f4b8ccef29c7256b759fbeba07641c44cbf16e9d3d448ceccf8` |
| Lex.LifeMoments | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 6 warnings) | PASS | PASS | 54 | 49 | `bc6d09fde0525a909e327806cad6c717288c0b3c66cf96d9c8a50f7bcce6a46a` |
| Lex.LineageCharter | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 38 | 35 | `0eab3ebd649a124b0c79635ca591cd43802b18752caf2345a962423219ff1dcb` |
| Lex.Lineages | m22 | Apple M2 Ultra | PASS | PASS (5.1 s, 2 warnings) | PASS | PASS | 199 | 158 | `b6865265883a9ec120b85c8d1c32f4d95c8c993da124eaae91542a6bc01ba8ea` |
| Lex.LineagesII | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 26 | 26 | `e2800c3e9a3029e15d4be39eec40e5b6a55db2b4f606d6b82c46e2261d2c02de` |
| Lex.Litigation | m11 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 256 | 179 | `955230ba60f7405c1bf590c8f926f1badc798cdec5b255a4f71f28bebcd65a84` |
| Lex.LongHorizon | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 58 | 48 | `7527dc28096160515d5d2408b81677614caf7ae2e5c102f0c83b9e2eab0349b6` |
| Lex.LongRun | m11 | Apple M1 Max | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 200 | 154 | `3f7bd07f946e9975b35595daa69433c33e3da653e734dda3ebd34b868ed16da2` |
| Lex.LossAversion | m41 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 68 | 63 | `ac1779f9ce58fb43e65a4b1376edd004b807254dc32c0fbc4da2dd5dfa7b49e9` |
| Lex.LossAversionContract | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 2 warnings) | PASS | PASS | 22 | 20 | `84779d49bf0982db0a14a7a8857f6b77c8f955047034ab9d690600f90447540f` |
| Lex.LossAversionJoint | m41 | Apple M4 Pro | PASS | PASS (29.4 s, 0 warnings) | PASS | PASS | 3 | 3 | `36a37bec9b13b8453cf686de21e673b89556493be2f8c9d78df3616383d19450` |
| Lex.Majority | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 290 | 241 | `b252da8cbc2f164268e954cf7667eea1af8fb630db1d419d3b7004cbb1a1a024` |
| Lex.MarketFailures | m11 | Apple M1 Max | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 300 | 246 | `2c6b9e5fe7362b27f03c00c7318abcfd75e49ddd9eaa1c8a391b0cf42f58afb8` |
| Lex.MarketGaps | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 2 warnings) | PASS | PASS | 79 | 58 | `7b54ac5996e8d78e8f577281e0b87f249c33a49120c31935aa7f4b990e58403b` |
| Lex.MarketGapsII | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 2 warnings) | PASS | PASS | 24 | 21 | `c83b088fa845d489308ff9627774d1ebb38eb41357e2382f554b17fc0d3537b5` |
| Lex.MarketGapsIII | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 31 | 27 | `e11e59d5866eb2df7af309cc1eb7ff1a2332465149a294f13d7f58553d7fa857` |
| Lex.Markets | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 191 | 127 | `8412d5fa1bd43e396ba9edcec5ca90100488d6c67470cc3b80d408ec6b1b0000` |
| Lex.MaximalLotteries | m41 | Apple M4 Pro | PASS | PASS (5.6 s, 0 warnings) | PASS | PASS | 54 | 43 | `7e4d1a570621db836a91ea501be3f6d0d598bb287ff8dfcf693faa157a8db5ea` |
| Lex.MaximalLotteriesModels | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 27 | 24 | `78891b6610df57b967ef501f628484cfc7d79270ab65c315a711b7a64809a553` |
| Lex.Mergers | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 14 | 14 | `c3ef5beaf03d4837132afc6d5af6f5af2cec42c3f37b9683a624c74606e80725` |
| Lex.Migrate.AntitrustW | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 7 | 6 | `4fc5fb63c99c4337f38509886bb6ec3cd082743e13c00b3e1f4a92da83b6918e` |
| Lex.Migrate.AssociationsW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 9 | 9 | `0993bbb2cfa1c39a4c541d413d0ad596a0fcc703a174dba16f42376f27d43fa4` |
| Lex.Migrate.AxiomsW | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 49 | 43 | `b55610b0161a321ec9a11d5513d94401436ba6f91c4f3a0f57bbcea7c2bd2b8f` |
| Lex.Migrate.BasicIncomeW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 1 | 1 | `a32410892dccb9bb08033d9f2412b23b68f5ca861cbf4c3013f5a085b3da7db3` |
| Lex.Migrate.BenchmarkGapsIIW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 5 | 5 | `c7cc23581bffc7b8c24892508a3defb85c5fc0c082b4588c603ec3f2b383e463` |
| Lex.Migrate.BequestFiniteW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `3341dd2741f26f3a8b456cefd4ba30bb4780b6c8e4d19dc4700fef08c3392f8e` |
| Lex.Migrate.BequestJointW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 1 | 1 | `61e37dab68db2bae1548f66797a5a032e95bd2f385fd8b1c2a143420f68dc298` |
| Lex.Migrate.CivilGapsIIW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `01ff8b583904ee530a1d93d63d7bad8f974f7ba10264f3f98394980cf946ee17` |
| Lex.Migrate.CommercialFinanceW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 2 | 2 | `5067aa17cf656717e522eb95906169bd7e6fe2e1666ff57bc1fed62c0840f47c` |
| Lex.Migrate.CommonB | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 20 | 16 | `3082aba14674ec5b32a6e7424253c486be83e749554a61163a40cc20ebece564` |
| Lex.Migrate.ContractsIIW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `2a036e96819e3c5b444d8dfb07089be67d4b19c369de0360ce6543f4ec556079` |
| Lex.Migrate.ContractsW | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 2 | 1 | `83712349016eb72b18bc427e606042633ffc6b4be50af89c5af6fb1387ec88ff` |
| Lex.Migrate.CorporationsIIIW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 7 | `d8fbe6edc9be839aedbe6c200284b340de6e120006a0f4ba1f66846a77b7fe01` |
| Lex.Migrate.CorporationsIIW | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 14 | 14 | `9d7ccdaa65616d36b3ded412565b877424d9378782f6752e8478806d979d5544` |
| Lex.Migrate.CostBenefitW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 5 | 3 | `4e869c38772fff4756c218b08c9974d49c3c7c99e692034688aab14139443c28` |
| Lex.Migrate.CulturalPropertyW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 2 | 2 | `e33d3973647de97cae63b17af52171a7a6ce6bddf2453eeadeb1ae5d9facb457` |
| Lex.Migrate.CyberspaceExclusionW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `51b90081c67b9dce959fa14c8f6268785e6e565554bae3d7ce385bb045873ddf` |
| Lex.Migrate.CyberspaceW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `d71f8598a9b566d978f999d73ff4ecd034fc2dc03a542faeefd4bc1cddbf0989` |
| Lex.Migrate.DerivedRMXIITUW | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 4 | 4 | `df34da8396a57561a163758022fbcca81209b0aec373e8d1a73ddbcd572a52c7` |
| Lex.Migrate.DerivedRMXIIW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 3 | 3 | `9756680967fd4bf33615cb0e458c2bdbe263a325fa95832e3c2d14913cf438d0` |
| Lex.Migrate.EmploymentW | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 11 | 11 | `5394ccf28a0b2ede2675519166b36df3cd2e27797241b680eb2433031158c03a` |
| Lex.Migrate.EqualityIIW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 8 | 8 | `e8fa11477dc1b95fd40aec29332df781a009a6834005de0a3880279cdc58ea70` |
| Lex.Migrate.ExportRenewalW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `e9b0c6e789f4d5ab6a7fb27a9bd794e444e0c2f632b98209d4f335689bd8437f` |
| Lex.Migrate.FamilyW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 3 | 3 | `4eddc6dc4fd65d429a019a42119b642ea7cf41470cb1c1543a0b1468803ce631` |
| Lex.Migrate.HealthW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 3 | 3 | `83a827e8df042c437a888606a9f8a10ccec41f6b309195cfca7701513a3719c3` |
| Lex.Migrate.HumanRightsW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `825870e79fb4320a8c0e5e46cec6ad40be48e7aaae718a0a35d7ebaa21b5669b` |
| Lex.Migrate.IPIIW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 5 | 5 | `b472458c2befe0a22d9aa24a325f16ddfa28ca42c3214fe34a3f1d81d90843d3` |
| Lex.Migrate.IPW | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 10 | 10 | `da2f493e34b134bf15b4b333317d7a10e03d1c098aa6744d6f5522d96f9abd32` |
| Lex.Migrate.ImmigrationW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `d8e21e2611c8e1c005829c29764c5da4e3bf66864b62fcf7183398bc156f6e68` |
| Lex.Migrate.InsolvencyW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 3 | 3 | `74de7a4fdb62ada8181562b58a1cca780d174ca112ffc19f7ac738fdb0d6c9cc` |
| Lex.Migrate.InsuranceW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 3 | 2 | `8b81eee9667b2c735bc17e8f9dc5bd247e7c01e4b011ff82df6b278d1a77fd02` |
| Lex.Migrate.IntermediariesW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 9 | 9 | `68bb6940e4544bbee81ec3cf17d713998a1cac26d499b677621d1d2d24b28a55` |
| Lex.Migrate.LineagesW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 1 | 1 | `66eb1dc0fe5f3ac1afd311eca9aa63c9ef39663136dd7373f5c77aa68102ef05` |
| Lex.Migrate.LitigationW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 4 | 4 | `850e04c851ef6701559d0c413bfc6969934a5dee69f7e0cc9a900c814b89ba47` |
| Lex.Migrate.MarketFailuresTUW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 7 | `049e5e23fc4b0045a51fb803403d729088f86e8d00bceacfad428510077df845` |
| Lex.Migrate.MarketFailuresW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 4 | 4 | `666755ca71c25f8bed424f6e211e9ca77fd3c23b75a1a08311e1886cd1c2ef05` |
| Lex.Migrate.MarketGapsIIIW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `1ffd2353b225a3c600174b6f0fc68e504fd660f096795ece23f89190be5c32db` |
| Lex.Migrate.MarketGapsIIW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 2 | 2 | `e1b3fd1520dce160ccc369fbb6b7802a1fb479aaa36d3f4a3d4eba86eeed2a49` |
| Lex.Migrate.NydMxiMarketsW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 3 | 3 | `de7ab6bccc7b3ebad5d5061686b13bf124efbc504ccd218642e2a9c4dc4ba7fa` |
| Lex.Migrate.ObligationsW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `ac20b377dfd877a94b1c58b4a04cd2434beb144fb8379344a68ff9c542f9d1a2` |
| Lex.Migrate.PolitiesSignsW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `7ea84a16c24b9a4c1ba13c0c83e2a4b5d25932c82ea824966c87b16f9e3c7b64` |
| Lex.Migrate.PolitiesW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 3 | 3 | `9ae4e178518d4e74a47cfa634bcd61541cb4185fd173b997c02af9bbf409431d` |
| Lex.Migrate.PremisesW | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 18 | 16 | `934c8b2b698e12986d0b0129aa262e888fd0de57ebf4519e572430a144f82b11` |
| Lex.Migrate.PropertyIIW | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 2 | 2 | `713ca987e75114a6423d6c0f7867e508491016525f2843a02946b2e0a9d10d97` |
| Lex.Migrate.PropertyW | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 8 | 7 | `dbded5108eafda9da94483aa43f003c242f4558d073a130307e85ac45178eabf` |
| Lex.Migrate.QuickWinsW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 7 | `d88763f6f3f8aea98ada514ed251db5ab6ea376e7898e260ffa1baffe93a42d7` |
| Lex.Migrate.ReachA | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 20 | 18 | `ee4c2050b45ce0b2c502c50cb3e54c17ad83932102795333226c7109077e7003` |
| Lex.Migrate.ResourcesW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 5 | 5 | `359c8e5a58244f8bc587f046102926e1dca4516c226f35dbb59e44a0bb6a2738` |
| Lex.Migrate.SecuritiesIIW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 6 | 6 | `3dd603836d717cf03551cddf89c1ce596c0a9d6dfa7c9c73f88d0551c245edba` |
| Lex.Migrate.SecuritiesW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 7 | `52b079ffa2d164501ec97735f407526b634e5b6529aa37558ae63033524787fe` |
| Lex.Migrate.SocialInsuranceW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 4 | 4 | `026d668486aa9a682b72b8bf2862b41b626b7a1dfa866b5938a7f7c6f7525c29` |
| Lex.Migrate.SuccessionW | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 2 | 2 | `47b855779129c9de7e739581456c0c2cff85a7889efe444fd763cb59a5057d0b` |
| Lex.Migrate.TaxBasesW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 2 | 2 | `9301ecef4c7be06cac5894246fbb149b1861cb49796e6112de876cf7ed23b5aa` |
| Lex.Migrate.TaxFinanceW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 1 | 1 | `fcadbaabf12e5c81e91b53d5d332f2bf73e9f138dcca2a408668f27fdfd56fd3` |
| Lex.Migrate.TaxInternationalW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 6 | 6 | `44790e22e988da4b0ad2b4af079132a0ed1dbd5031ac3290c5cbda180c33bdaf` |
| Lex.Migrate.TaxW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `8aca30f3684db164a8c162aae98477000800d17f27506b84314867cb7f1f101f` |
| Lex.Migrate.ToyGeneralW | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 1 | 1 | `f4d3d13c1320978c1a2436dd9260dd6212f19778b160427bfc727840752a2b25` |
| Lex.Migrate.TradeIIW | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 7 | 7 | `9c5676c5e18df685726c4fe3c5f465f2d8813d4581ef1f8e9b5208e362d0fd57` |
| Lex.Migrate.TransitionsW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 1 | 1 | `593c9831ef67b051a3e9d2250f9f35ff7136e40ac2a4469ac8587dc69be42fea` |
| Lex.Migrate.TransportW | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 3 | 3 | `347c463ee550a7e6b3f3dcab59c1d952906cf9638e0d565da721efa732e8286b` |
| Lex.Migrate.TreatiesW | m42 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 1 | 1 | `460100e80c770bfb349bdebc312ef79b12158bac55cf97f15221852fd9933534` |
| Lex.Migrate.UtilitiesW | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 5 | 5 | `f053b53f901ccfbd4f81e8e4e01a6a0f6a26634c5a4d693bf56ad8f7fea32a8f` |
| Lex.MinCascade | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 61 | 47 | `f35bbb4165bcf4f288ba9e5e0ccba1ee060926b05080c59a2a44086c9202a7a5` |
| Lex.MinCascadeModels | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 127 | 120 | `95c88e870aedafa90ec69aa91ff5a0dad5fc4e701ebe9bb96769ac11b6c25b2d` |
| Lex.MinChoices | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 5 warnings) | PASS | PASS | 42 | 32 | `d6d93e627dfafe6cef901ef870fb06ca797df42b0aac97afc1357f7ed8a8eff4` |
| Lex.MinChoosers | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 39 | 34 | `a33482dd2b61415b407412a5d50f2fccfa71c20b885bc9e67d036172c9602673` |
| Lex.MinChoosersCore | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 6 | 6 | `3feb7887a85671dfde9f8fef2e8a6e796cbe1032a53441ac31dfe17b61c2bcf0` |
| Lex.MinPremises | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 22 | 20 | `57c91d73ab85dc112e3258557eeba07c37c254fe11a12674cce1e5618607f7ba` |
| Lex.MisuseConduct | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 60 | 42 | `04d4ed11749c28028a1f7bf7e03f49506f3cbf7d2246975e0b208b1b80e3d2d4` |
| Lex.MisuseConductAI | m12 | Apple M1 Max | PASS | PASS (4.3 s, 2 warnings) | PASS | PASS | 84 | 73 | `94e436ad028632f02d61b659b7e15eb30d8fee339fde81905c7d2f617312de16` |
| Lex.MisuseConductConc | m12 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 45 | 37 | `21a2b16761b6ada24474a73220237d8bc5a8d5fb03521415d41e6b54019585ff` |
| Lex.Model | m22 | Apple M2 Ultra | PASS | PASS (4.9 s, 1 warnings) | PASS | PASS | 127 | 104 | `c6bd3ea81163b803e512877015f434e0d8f4c2a8435df19379e737fa080e6b9b` |
| Lex.ModelCertify | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 34 | 22 | `51cda7a91e8a6d984f6178ed242d9db5e9ea5037dfb27614f3638ee9dd209d07` |
| Lex.ModelFormerRules | m22 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 2 | 2 | `b7e259121d6191fe451177ad083f9ac6d6a8adbedcbe381ef1c29c6039d40521` |
| Lex.ModelPriors | m22 | Apple M2 Ultra | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 35 | 28 | `8210e24e6ab2492f4eff887a3e41f3e933a8de8ded5633997a9e80470790cd2f` |
| Lex.NIProjection | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 39 | 31 | `7aba83c423284f252e8e54f122f83084aa3ba29f3adbd3634aad6569d5564345` |
| Lex.NIProjectionCases | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 15 | 11 | `8e219fd9d31f5a59bfbb7e564bade42eef3c97a321562ccbbb246f5b353fe451` |
| Lex.NRSPremise | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 29 | 20 | `0db86c7435da02e0017fed9231c4de5dfedae6f574633f2f8b81dd1343fb2317` |
| Lex.NYDCivilContracts | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 27 warnings) | PASS | PASS | 56 | 41 | `009fa3e24161bc371c9ffe84d3a446cd089c658eecd02f204a1f04f23a32576d` |
| Lex.NYDCivilG3 | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 8 | 6 | `dd2732da64ca19ef216fdd86f2a7a3eee6e055d1010bc136d37d8c9169accfd0` |
| Lex.NYDCivilMixed | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 15 | 12 | `7bd105cea088e05371a02e7ba1b0725cd6b6f9585c0f5322aff2c4ef0e15a822` |
| Lex.NYDCivilTorts | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 7 warnings) | PASS | PASS | 26 | 15 | `54c35190e1e2494f510a515844c3dcfcee7e56580a78474480ce118a72442dea` |
| Lex.NYDConstMenu | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 17 | 15 | `57e28fd6a43eeecfc60a03c88b98b60ceb73707ca984eee8db5e2ee3af27d44b` |
| Lex.NYDConstPair | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 40 | 32 | `8230d4f941f3e4b6ded02af31510f333b359bc2cdf879394bb6ad4fbe790e780` |
| Lex.NYDConstRest | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 4 warnings) | PASS | PASS | 9 | 9 | `b87e73de893aadb0656063bb75c2035017af4470b86ebd39e032d441afaa03ca` |
| Lex.NYDConstUses | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 10 | 10 | `db31c7d489394c9542cefab4a30b07a78425e939cc85851dbfe4c0e8ecc6d284` |
| Lex.NYDLimitsAnimals | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 12 | 8 | `0586527ce4efc27933ccaa52e3dc4254b1232a549582c30ff0d0d6073c08d621` |
| Lex.NYDLimitsBurden | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 25 | 19 | `75cbb6c8100a0ddaa8b27871e6f98c886a1d5f38cd360d6ccd9ae33f39390665` |
| Lex.NationalSecurity | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 49 | 44 | `b9cf1369b34ef90c93b7d7f24789436970df375e704dda110371b5fc2e3b2c2e` |
| Lex.NatureRiskTies | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 18 | 17 | `202184a72b4787e9c0c699c084de3467e21e49031a8806647b87dfb752e9bebf` |
| Lex.NetSize | m22 | Apple M2 Ultra | PASS | PASS (10.5 s, 0 warnings) | PASS | PASS | 72 | 55 | `152db1438afa2e9b7087e8ba2df42fcb27455477802b735f532f06abe2c39c3c` |
| Lex.NoChoice.CivCrim | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 18 | 14 | `304566256d6b697fe8a7a8d7c97d41eb202a2f3e581aa2994136ab1a19562f15` |
| Lex.NoChoice.ConstA | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 45 | 28 | `0ec69d4655bdd2667634caed1a67ddc39ee5e2f554d689b3ef4c09a35d5c5037` |
| Lex.NoChoice.ConstB | m21 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 10 | 8 | `020d053d186af1cea703490bb9fa086c293ca43fd81e03992e13eb4f0f65ffc8` |
| Lex.NoChoice.Courts | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 6 warnings) | PASS | PASS | 87 | 32 | `443ba496e9b7c7a2e6980c110d1d3d888f8bfb3c35027dcbaa8823cb00408a90` |
| Lex.NoChoice.Markets | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 1 warnings) | PASS | PASS | 15 | 12 | `26d49ca6d17c7e9e2dd6107f9daf9eaf09aa9e007b9bf178aaf03888e1782c72` |
| Lex.NoChoice.TaxIntl | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 39 | 31 | `d7698d1c17ae621f41ff477eb20af66278655242d3d4d8059937456d3b086e04` |
| Lex.NoLossRows | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 74 | 69 | `35b599d65328695e2b84ed3d4ac7da8ca3d0b4cf53ba4f4d5324f8b5c3672b0b` |
| Lex.NrsDrop | m21 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 10 | 10 | `24a0102cda5e59bd4421dc34d239523994d0d26957c6a87cbf7aee80b4cf55b7` |
| Lex.NydFinal | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 1 warnings) | PASS | PASS | 117 | 90 | `28145b5a4c8cbd69753141d61710f450fd551d4c7e2840c684a70ed236ccb0b9` |
| Lex.NydKrCourts | m11 | Apple M1 Max | PASS | PASS (4.4 s, 2 warnings) | PASS | PASS | 91 | 44 | `693004572f9681ac1b79405c412925b42e4ffbca84a8d1e8a5389721dc89560e` |
| Lex.NydKrCriminal | m11 | Apple M1 Max | PASS | PASS (3.9 s, 13 warnings) | PASS | PASS | 84 | 47 | `e5b000f1984626af65a3556406ed0a9da9ca97c348c45894a9b7cad2f3071e0f` |
| Lex.NydMxiIntl | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 1 warnings) | PASS | PASS | 47 | 40 | `66e2a9af505f925882d51d98512b51dd9c99295304418f851918e73ff078fb84` |
| Lex.NydMxiMarkets | m11 | Apple M1 Max | PASS | PASS (5.7 s, 1 warnings) | PASS | PASS | 73 | 43 | `7ddccec44c1a965762eff3fbec3aea21e8c6b11f9599f869750ebc0e35fd7e79` |
| Lex.NydMxiTax | m11 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 65 | 58 | `dfa5493a27b684f43812deb07bd9a0a7e7f626c4ffd941ba9c98c4d9877b4414` |
| Lex.NydMxiWelfare | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 20 | 13 | `03793829628a1a46ddddc8db673e5a59bd4ea62c07d17dd18c60cd73cba88dcb` |
| Lex.NydVatCost | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 82 | 44 | `4580f17c292d7aa397fe05ca0f30120b4a41f90be88fedb3c226b76c69f57a40` |
| Lex.Obligations | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 151 | 103 | `6f40c320a3167a1d355c9c3621752e2883cf3895753a52d06338a8b073aa8052` |
| Lex.OneMenu | m21 | Apple M2 Ultra | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 86 | 75 | `731613de1ab4a0c1371fa472a954c7961bc1519519a04a116754d358bc3aecce` |
| Lex.OneMenuModels | m21 | Apple M2 Ultra | PASS | PASS (4.6 s, 0 warnings) | PASS | PASS | 68 | 47 | `e4dd01d7e56247256a83a08f4c31f215eea1a9c8cb97fc13a7b9dc6e1894b53f` |
| Lex.OneOffKilling | m12 | Apple M1 Max | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 136 | 76 | `b72720e0c0a2a0118345008dd885be99f5219692b9c45bfb2e5fa88276e0eaa2` |
| Lex.Organs | m22 | Apple M2 Ultra | PASS | PASS (5.4 s, 0 warnings) | PASS | PASS | 395 | 239 | `ab4c02feae895d89b918b3581800c61d2a8b8f4147d7162e8467860c74d55dbf` |
| Lex.OrgansII | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 51 | 44 | `8e1c40ca0f47cce06d7c1356bf1af51a5638c7bda45918d751d81ea34827416f` |
| Lex.ParameterBounds | m11 | Apple M1 Max | PASS | PASS (26.6 s, 0 warnings) | PASS | PASS | 35 | 29 | `c73102b47f84a53f02289c967778710f390f99055c84736f2bbe49054922c84d` |
| Lex.PaternalismInfo | m42 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 102 | 62 | `98448c7815579d0cbedd5150e748885f5a8b0d6f4ebdf34914e51b5a8e82414f` |
| Lex.Peace | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 86 | 78 | `ffe4f20c5b62e4cb964cd32a60b74350b83a634dce4f81782e6aad4991eb6992` |
| Lex.PersonalRights | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 1 warnings) | PASS | PASS | 203 | 140 | `ed3f3c54435cac589fa847f2090795b2b6001d46009c4dc128fbff88d1b93a4a` |
| Lex.Policing | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 113 | 95 | `e3b2a8726c14a7ad9300d4b696d87bb2fed8b22bb2403d7e765b1fbb7bff9542` |
| Lex.Polities | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 222 | 181 | `5b073c3231d04177a0e627f1fb471362e9d74d7ab0c4e06001caddfa19c3101f` |
| Lex.Population | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 217 | 143 | `101d9878925e3cc92080cc62600eedea152a7dfd952191aa65084e72f940a54a` |
| Lex.PremiseBreakpointsII | m12 | Apple M1 Max | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 26 | 23 | `c00d558f2b9b5f6e1ef3bef440296c60268a3f3541739c8d354f88b00828c18d` |
| Lex.PremiseFacts | m12 | Apple M1 Max | PASS | PASS (3.9 s, 2 warnings) | PASS | PASS | 32 | 25 | `84386a22aaa0cc68421de5ea2486b23f3d35df2f3509f7106f3d9c45d76fb57c` |
| Lex.PremiseFactsII | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 55 | 48 | `31c98df9f5621a7d9df2eeb75f4c197508e58f0fa41836144f31f1d6039dbb0b` |
| Lex.PremiseUT | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 57 | 36 | `ec733b73b0bb7f5695fc8c9f6c06f4592105cf87d0de7eba712ebebad7c48428` |
| Lex.PremisesDerived | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 3 warnings) | PASS | PASS | 69 | 61 | `0e35c7eae0e9af1d43a419e1ccf535498dd67fcf0f264585175b3b898763ba98` |
| Lex.ProcedureContract | m11 | Apple M1 Max | PASS | PASS (5.1 s, 12 warnings) | PASS | PASS | 115 | 72 | `5146315ce45986e3ed0c106c237c63e429f3adffdbda82d21a7c0a16ba560d71` |
| Lex.ProcedureContractCore | m11 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 6 | 6 | `49099019254f889eff0e4d58c25e489c3d6c9097e710e733296230c4b4348aea` |
| Lex.ProcedureError | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 27 | 23 | `ea7f83790386b1c2dfd32240e9558845c7d89459e8d02de6ef1dd770a93bb3a2` |
| Lex.Profession | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 88 | 57 | `74998d20e5983c18f1d678e87184a16e17619ed4eeb358522a1307da7a25dcaa` |
| Lex.Property | m41 | Apple M4 Pro | PASS | PASS (4.8 s, 0 warnings) | PASS | PASS | 293 | 194 | `e4407a09638212855442d864ed7c4dce701b593e1f36d99cb60947feb64916ce` |
| Lex.PropertyII | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 142 | 109 | `b0f781e92a51c1a787d4c9fc5e282f084f714a6d0575154c963a6296513e095f` |
| Lex.Proportionality | m41 | Apple M4 Pro | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 381 | 296 | `e111991c91e22127ca21a6e5ee4c3061328b6aab502e5a6069d5225083ec2b43` |
| Lex.PublicDebt | m11 | Apple M1 Max | PASS | PASS (5.3 s, 0 warnings) | PASS | PASS | 234 | 167 | `af757f214300d637eb59ecfe6d45d78550b86edfb952692c84b01d40991b0fc9` |
| Lex.PureMathII | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 27 warnings) | PASS | PASS | 99 | 72 | `29cf81c94e8908a1fc6f7860eaf79c06c01793c264dab5a45de303700ffbd6c5` |
| Lex.QuickWins | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 50 | 43 | `d96c31e2c0364240840678062ee4b524f2d7a813f97275a0ef621f1baf5d2016` |
| Lex.QuorumBloc | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 15 warnings) | PASS | PASS | 83 | 53 | `cb47dbc8696db85d299b23b9518008a75a1da11537bfa66d01b43b4c635aea0a` |
| Lex.QuorumSize | m22 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 95 | 64 | `9ecc4a358409c207a2586ccecb41fcacc7d22444c119345bb9640508e66cc868` |
| Lex.RankFree | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 53 | 31 | `b900f22031dc82fe4a4d2a419db3b6311a8d2b0caafe018cc1cf22a7cae7e07d` |
| Lex.RankedRules | m22 | Apple M2 Ultra | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 201 | 101 | `6de5b6e7df7b808053e5d67996dd900d2d978a17fdf744a7da6b10cf3b6ebc28` |
| Lex.Recount | m11 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 49 | 31 | `cb1c5b6f23c70ac8dcb908225e84e4e57a0b9796e0eb6e83a0abf9ff6dbfe244` |
| Lex.Rectification | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 1 warnings) | PASS | PASS | 132 | 94 | `5357bfd77f2943e0ec6d116e11b9dcdba36ca719bc712fe38effdee1c5687089` |
| Lex.RecurringMenus | m22 | Apple M2 Ultra | PASS | PASS (9.3 s, 0 warnings) | PASS | PASS | 10 | 10 | `c2c45f4b7f6659140a41c1a31665b0551601cc30222ae8785279b4dc020fa36b` |
| Lex.ReferencePoint | m12 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 99 | 80 | `30e1fceb26b55dec065ee1f0d9afe06fca5c1f0678fb39839d50119cf798ef9c` |
| Lex.ReferencePointTyped | m12 | Apple M1 Max | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 11 | 10 | `2d9720388f2db10d41f446f885a0adeb551a740df624851548e6019045c0d67f` |
| Lex.RegCivil | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 3 warnings) | PASS | PASS | 9 | 9 | `d3bdde78a9848e6b2e0116faf38fb8373558576305da54c791f7be9074c43c68` |
| Lex.RegCivilRanges | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 1 warnings) | PASS | PASS | 5 | 5 | `c5856dcd4e60dca5b0132498ce98ecf397ced60148e053ef496cadad06c35f22` |
| Lex.Regulation | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 72 | 62 | `b7671d019ad9f56dd3f3c9dd843879fec348b856a0bb25ecab17c9c62e420b64` |
| Lex.RegulationMenu | m11 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 42 | 37 | `50a5b15fdc99b243bf5f44a2703db48266d43beed3a3c534e16e9998df0b4f32` |
| Lex.Remedies | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 1 warnings) | PASS | PASS | 100 | 71 | `d0252272ad10907dd0341ac9824c277f7ccc786badd94b2374b1494d88749dd8` |
| Lex.Representation | m41 | Apple M4 Pro | PASS | PASS (4.1 s, 1 warnings) | PASS | PASS | 425 | 288 | `d32d97fb31388619af8e3afb05004a862ff51377e63d9957389075603723031e` |
| Lex.RescueRefusal | m41 | Apple M4 Pro | PASS | PASS (2.4 s, 0 warnings) | PASS | PASS | 25 | 19 | `aa2fb4fa3a0aca41af342b4756be018fe893dae9ca8a99696aa76683123d03b1` |
| Lex.ResidueCivil | m22 | Apple M2 Ultra | PASS | PASS (6.6 s, 2 warnings) | PASS | PASS | 95 | 64 | `2eadf707c139f7b5f2540fd1589651b1bf45194ed40fc15ce000292c11ada94e` |
| Lex.ResidueMarkets | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 35 | 33 | `39fc680b9d773642ed3f31517fda25ea26d86feb776bf326edde31c4ee9a941f` |
| Lex.ResidueOrder | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 44 | 37 | `519ba16fd817c8b9d8ac2cba7f4d67214a9eb0980c24070a78dd6e62ba8eae61` |
| Lex.ResidueRules | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 75 | 43 | `c2c1d97741bdf83667f68cad0c47eb1d639df59bfe49e109e518755dea80348c` |
| Lex.ResidueRules2 | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 43 | 33 | `8049e0007253dfa167f6b24ebd8d49b6d895a0f3099565d66427f200ca988b85` |
| Lex.ResiduesBar | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 3 warnings) | PASS | PASS | 31 | 28 | `59d9ee77318d99df68f2cf445ea9a51c9d4e9052cb023c9e21e3bb3d2c2e218b` |
| Lex.ResiduesUnit | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 49 | 40 | `f4f088880b6b205dea648656cf5cfdd86df8e071cd8b1724f450c5e461b4c154` |
| Lex.Resources | m41 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 108 | 92 | `be5f078259ea6ec1b20c1766bdccca22cbecc09c94b94e004644cd6f612ceb1b` |
| Lex.RetreatRegion | m42 | Apple M4 Pro | PASS | PASS (5.0 s, 0 warnings) | PASS | PASS | 83 | 60 | `b49ecc2b43eacc73ce04141a5658ecff18f20beee45c8a079f3c3aa3847d3826` |
| Lex.Review4.Inheritance | m41 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 29 | 24 | `859fadf9dbbff2547e247a45481b30bf7faed290e48aebe33a787d4623b3aa33` |
| Lex.Review4.RestrictedTrial | m22 | Apple M2 Ultra | PASS | PASS (9.5 s, 0 warnings) | PASS | PASS | 77 | 37 | `9052594e3e37f57244b8ebf2aea207f9eb9e19fae0f08da8b13b6094b8a1215c` |
| Lex.Review4.Threshold | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 37 | 34 | `b168b2d18a0eda23b96c640a7dc3582866b63375677764f633aefa614909bdfe` |
| Lex.Review5 | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 56 | 38 | `f7c3ae82a4f3668bfc37e23e4c4d51b8830e99408911d5629bbda8d8c451c674` |
| Lex.Review6 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 17 | 15 | `00c20bca9eea4980ed25c278609dd3941b831a81680096a1b3a8caf7668aaa96` |
| Lex.Review7 | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 11 | 11 | `50cf81cb54ed0cf0b921fe0aa6b3cb365ee97b5c06c5cafd033502562e5e5fd2` |
| Lex.Revision.Art36APG | m11 | Apple M1 Max | PASS | PASS (3.7 s, 2 warnings) | PASS | PASS | 25 | 19 | `8bdb3e16b3e0e3367a4e0b9de31a03e3a05fadd6ab92211396ae7dae5db13e9f` |
| Lex.Revision.HandThreshold | m11 | Apple M1 Max | PASS | PASS (3.8 s, 1 warnings) | PASS | PASS | 16 | 14 | `711ac8b97383670918e2b05ea17803143c89dd26574201a43af4157aa819e196` |
| Lex.Revision.JointWeights | m22 | Apple M2 Ultra | PASS | PASS (3.8 s, 8 warnings) | PASS | PASS | 15 | 11 | `280c4fded276d84f73fd43cfcd6a2a26d65a025373c5bb50a9a7f1afc75af7e1` |
| Lex.Revision.RejectionChoice | m22 | Apple M2 Ultra | PASS | PASS (4.3 s, 8 warnings) | PASS | PASS | 57 | 43 | `e7fca3a43f2448c2ce2784c3c4ecf0bf98078c6be4f258c195579bfbca531e4f` |
| Lex.Revision.TestPriority | m12 | Apple M1 Max | PASS | PASS (3.6 s, 5 warnings) | PASS | PASS | 23 | 22 | `575680d5b3c13119169d79aa5df8f21d2bff3966827f6e8ba89f19b103a8a377` |
| Lex.Revision.TestPriorityCore | m22 | Apple M2 Ultra | PASS | PASS (3.3 s, 1 warnings) | PASS | PASS | 16 | 16 | `2ec5431a64b51591553747b522482d40d48a146201231f4b9d55c6cf7c260c5b` |
| Lex.Revision.Twins | m22 | Apple M2 Ultra | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 11 | 11 | `a8942e5c2d6fc43cd92fea8a42f72a374fa5ede55c11ecde3bf96d9168447f50` |
| Lex.Robustness | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 23 | 20 | `816727031c694b4dba834b1ca46f6499a56490282227112fca6340e54e546535` |
| Lex.RuleResidues | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 37 | 32 | `8da3643787ec9eb64eab83345e3d7a2d914af691d097baf66fc394c215b75622` |
| Lex.RulesAbove | m42 | Apple M4 Pro | PASS | PASS (2.6 s, 0 warnings) | PASS | PASS | 60 | 39 | `e6785a5531b1e915bda165dc4de3e8553509f75b62d48d75996352e3d8837cfd` |
| Lex.RulesPresumptions | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 1 warnings) | PASS | PASS | 61 | 30 | `94168764081b0424039e8d0c325c8f662bed1d04074aeb96b603f4d6de95d53b` |
| Lex.Sanctions | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 228 | 158 | `c51f63c3ed882fed08a5a6fe4bdeeebbc0a5bd162e0d090116b0a3c465a19256` |
| Lex.ScaleConstitutive | m12 | Apple M1 Max | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 3 | 3 | `f255160bd5ea22392f4805bbb0403152716acea4ecfeab0e2b2ea025a30b4116` |
| Lex.ScaleKinds | m12 | Apple M1 Max | PASS | PASS (3.8 s, 10 warnings) | PASS | PASS | 29 | 26 | `fad27b434b9619cae24d8b32424b55a7a628fca3198efacadf5b4a5100fef9fe` |
| Lex.ScaleRanges | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 3 warnings) | PASS | PASS | 62 | 45 | `c8d02c9fc432e7400faa883cd657c6bf780debf870e0fee8839cc98efbb1d028` |
| Lex.ScaleRobust | m11 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 142 | 86 | `6cfd29967386a1d55d1cc59f2e310ebeffc7950cddd00fbdba6dfc97425f068e` |
| Lex.SecondGrounds | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 1 warnings) | PASS | PASS | 28 | 24 | `f5e08d9655aedbd28878b917fb630af423870104f7f5a56505ab7c90203c0d5d` |
| Lex.SecondGroundsRefusal | m41 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 12 | 9 | `e356714e4d1e97a1563d5f53856b4bee19bf98792acef16992dc9f56d071a44d` |
| Lex.Securities | m12 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 213 | 134 | `acddb3203a99fd8ef4fe218a3e69440e79e77149b61810bf5d15c8a8dccaa383` |
| Lex.SecuritiesII | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 140 | 120 | `accecd82c9bed3191821588ab6956874370df9e385dbe360259b79a7107b1043` |
| Lex.SettledFamilies | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 2 warnings) | PASS | PASS | 81 | 79 | `513928966e26aa002414aa535e59b94416c62adb12d43439e7e0620d48a000f8` |
| Lex.SharesGain | m12 | Apple M1 Max | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 120 | 108 | `8d6ad1ec49cf232d3ae3fcab13a7201acaef474a435c8c79ca7e5c82203f6722` |
| Lex.Simplicity | m41 | Apple M4 Pro | PASS | PASS (6.3 s, 0 warnings) | PASS | PASS | 499 | 319 | `d6df25bf43d7ff7c40fe880bf2e548a872148ff8dd843b1295ce8d11bcc740dd` |
| Lex.SingletonsII | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 18 | 18 | `a66e29151c2eacde861135020147c44b5637adda90c85f6355c650cf67eeff90` |
| Lex.SocialInsurance | m12 | Apple M1 Max | PASS | PASS (7.0 s, 0 warnings) | PASS | PASS | 420 | 207 | `bf59dc9a3363453c287ce3ac66750f735ba9634d77b5bc0b1b2b0e7e1a57a460` |
| Lex.Space | m41 | Apple M4 Pro | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 268 | 201 | `3b713252414edfcc18e01c97033fed8f147404742aa8905f65443bd641eb9c18` |
| Lex.SpecialPart | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 0 warnings) | PASS | PASS | 179 | 133 | `06b2c4b74fa54cfa34835b183ced5c6b22b0ba110c19b208e1e3d0b136dd77ba` |
| Lex.Speech | m22 | Apple M2 Ultra | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 204 | 124 | `ffa1f603330dbfe9ecc3b7d8121a285ae8b3db673abd80efd89d8f3e35c0e7af` |
| Lex.StandardsBurdens | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 165 | 102 | `1c8eac20baa0173ba92c1b41de66d6055fcaf8e63500bb9b6ae54c094645b5b0` |
| Lex.Standing | m22 | Apple M2 Ultra | PASS | PASS (5.7 s, 0 warnings) | PASS | PASS | 284 | 174 | `dfd859e0220e12ebd84fce922aa01ace5eee8a31077b6bf738cb54109269a62c` |
| Lex.StatusLifts | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 32 | 22 | `206a4428d11ac36836044fbd9567bf25ecf9fe7e702b962a9dc423fb4adeeacd` |
| Lex.StatusProxies | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 22 | 20 | `676f5e4ddcb862645dcab4f94d7a0d21be36a01884c2ace350ad4f1fa2c165e5` |
| Lex.Step1DefaultsA | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 48 warnings) | PASS | PASS | 110 | 106 | `dd574194191a131e0d96056acf265453f10c3354ecf9b92d290d56a255f0a9d8` |
| Lex.Step1DefaultsB | m41 | Apple M4 Pro | PASS | PASS (3.4 s, 25 warnings) | PASS | PASS | 242 | 168 | `4c61679620610277dc4bc2762cef461593177be6c2603777859718def061be51` |
| Lex.Step1Goods | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 4 warnings) | PASS | PASS | 65 | 53 | `c2657b290c604719347f223118ff07b7c55630f104026fc2a3def9216f749bf7` |
| Lex.Step1Products | m12 | Apple M1 Max | PASS | PASS (4.3 s, 4 warnings) | PASS | PASS | 180 | 106 | `3715bf733c9a42a492079018b0a14763500780e0c15e9ffb677e8970805c5a8e` |
| Lex.Step1Rerun | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 1 warnings) | PASS | PASS | 41 | 35 | `8d0d7e9d015bc2ea97348d7259c6749b913e91c055a44bb3042ead8c8e6f1347` |
| Lex.Step1RerunAW | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 2 | 2 | `7bd157a07eeaadefbf7fe21c4ec15a9eed5d16ce4356fa36bd2380c380b69c29` |
| Lex.Step1Residues | m12 | Apple M1 Max | PASS | PASS (4.2 s, 3 warnings) | PASS | PASS | 56 | 47 | `b7191612b6cc920aac74b77ff3a697e054342ee3a78e6c84f00b3270880d40e0` |
| Lex.Step1Veiled | m42 | Apple M4 Pro | PASS | PASS (3.6 s, 29 warnings) | PASS | PASS | 174 | 140 | `08d01d89e89e6427483228369bf4f042dd920b5c3f406ae07727c8accf79985c` |
| Lex.StepOrder | m42 | Apple M4 Pro | PASS | PASS (3.2 s, 11 warnings) | PASS | PASS | 162 | 145 | `5349b4afb33204b476d8044135d4052e63fc9d5a9b6d64b6561c8039be855b05` |
| Lex.StepsMin | m21 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 114 | 102 | `e3bab9a5bb9c413c8a567850baa16a0d73377c7612b63b54234631a6082161ab` |
| Lex.StopLoss | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 46 | 37 | `359b33fda74014560fc85ab0026fd25ae8e738967d099f5fc2218d8266e7cdbc` |
| Lex.Subsidiarity | m11 | Apple M1 Max | PASS | PASS (4.7 s, 1 warnings) | PASS | PASS | 232 | 156 | `b546c4916d20b021639b55477a79650863c6047ac9c7fe5b50d01ae3b4e21922` |
| Lex.Succession | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 103 | 76 | `8bfb6a2dffa16289c27282897b2c7583d379a1bfad02edcbd228736a32784c79` |
| Lex.Suffering | m12 | Apple M1 Max | PASS | PASS (5.9 s, 0 warnings) | PASS | PASS | 295 | 229 | `5e9e38234c31dbe3e5bd4609e3ef97a79bb9f00404e56b440340c62771899c21` |
| Lex.Supermajority | m42 | Apple M4 Pro | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 237 | 196 | `a1174e6aba44b82e1ba02e4d4f79df0d9cc28b02b05a7b9ef0dc09d0a3f1c9f6` |
| Lex.TRulesCut | m12 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 109 | 96 | `e0d6eda575fccaa70c39928388ea26ce3415552ea214410426852d83cd65d3ab` |
| Lex.Tax | m11 | Apple M1 Max | PASS | PASS (16.1 s, 0 warnings) | PASS | PASS | 397 | 283 | `2b77a46a282a390b62782fded43b48e663e47d5626b71eb21c0c8fb0adbabb1e` |
| Lex.TaxAdmin | m11 | Apple M1 Max | PASS | PASS (4.5 s, 0 warnings) | PASS | PASS | 93 | 76 | `405d6747290d2cb5649b7a93ea33dc37f1ca0ab064c98bb463b65da1976b2122` |
| Lex.TaxBases | m41 | Apple M4 Pro | PASS | PASS (7.8 s, 0 warnings) | PASS | PASS | 259 | 211 | `4164f693e404a02dfa30b361cfb3ffbc7df82a970b6c5b6e22298d74de2372f9` |
| Lex.TaxFinance | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 100 | 92 | `5a28c3dbf569b201794abb774b27f80ba8a3a487f1926358c336aa3d5acc287e` |
| Lex.TaxGaps | m41 | Apple M4 Pro | PASS | PASS (4.4 s, 0 warnings) | PASS | PASS | 71 | 58 | `e7e64010974dae88ff39c893f698077de86487c4fbccdd4a38d2a2ffc1d92bf9` |
| Lex.TaxGaps2 | m41 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 7 | 7 | `ada63e08462ec0cd2f8142fa09c0187b07d7964b71263e8939d5c497513a5f0c` |
| Lex.TaxInternational | m42 | Apple M4 Pro | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 104 | 84 | `9188ff531a1348b58654cfeffaca2d82979c7ae0b57c7ef5787058fe41ae79cc` |
| Lex.TaxSchedules | m11 | Apple M1 Max | PASS | PASS (6.3 s, 2 warnings) | PASS | PASS | 54 | 50 | `146af3380367f6c1977ceae8efde8eef5d61b27cfe7373701fb6551d81581e88` |
| Lex.TermAgeThreshold | m42 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 43 | 41 | `bbeed4b97d9edc94cd45b2cc5ea081ed6f21c60fcc14680b25b94f0227631057` |
| Lex.TermsEmergencies | m11 | Apple M1 Max | PASS | PASS (6.3 s, 0 warnings) | PASS | PASS | 288 | 175 | `723d61da16b17e54ee518ad9d7bed0117eff5c5e4bf7e3fb1dca0bb7f97278a5` |
| Lex.ThreeActors | m41 | Apple M4 Pro | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 433 | 357 | `3a57ba8af1185bd4d69305cd8262616a53626fa7d87f90f9d7473be41dbd51c3` |
| Lex.ThreeActorsII | m42 | Apple M4 Pro | PASS | PASS (3.1 s, 1 warnings) | PASS | PASS | 306 | 237 | `a1d6baefad4fdb5aa903545c93b19244dd7891bb5481ef5ac009a56fa5f35d3b` |
| Lex.TieBreaks | m22 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 32 | 26 | `e2eef86e9e84cdc4ec93e8b084a57212e12c901beb39ec8dcb275bb6aabe5933` |
| Lex.Torts | m22 | Apple M2 Ultra | PASS | PASS (4.7 s, 0 warnings) | PASS | PASS | 237 | 182 | `f0580cbb07ae738016980f2ada2aef7870e81eee6cef9af813870c2a9fbb82c4` |
| Lex.TortsII | m22 | Apple M2 Ultra | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 121 | 90 | `cc3e9a7bba9c58bf63439e919e04f3e9938ef3d2e901b3e17ab91b01c1e82737` |
| Lex.TortureReliability | m21 | Apple M2 Ultra | PASS | PASS (3.5 s, 0 warnings) | PASS | PASS | 14 | 13 | `6780d1b91bac4541b455015b978a9231c5873f6a59b96f0aa28bf1d8a8615daa` |
| Lex.TortureSanction | m12 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 50 | 28 | `503f7efcea1d64a04024f201677cfb34e3dc5723ffac15aae686f9ab74806d9c` |
| Lex.ToyGeneral | m11 | Apple M1 Max | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 206 | 206 | `3065ed5a5e9480052eb964103f8d9da72542bffc72da15d0548a2574ca9c1109` |
| Lex.TradeII | m11 | Apple M1 Max | PASS | PASS (5.8 s, 0 warnings) | PASS | PASS | 161 | 113 | `cc5cf2db7ee2bea55ac2826620839813d4a19e39390b102a8d4a0b24841ab23a` |
| Lex.TraitThreshold | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 1 warnings) | PASS | PASS | 120 | 73 | `567207278bc5f40edb3858e15cd2c8bde8749eb8465ad5c5050082ba43e75036` |
| Lex.Transitions | m41 | Apple M4 Pro | PASS | PASS (2.8 s, 0 warnings) | PASS | PASS | 104 | 85 | `3b828798602bf45435963cded5839cbe1e5be191d34f0406d92aa90f7a892e5b` |
| Lex.TransplantOneOff | m41 | Apple M4 Pro | PASS | PASS (3.1 s, 0 warnings) | PASS | PASS | 22 | 18 | `0e88131609c83e91581be4e0392dbde6ed1391506a1986704c8a16a997bff309` |
| Lex.Transport | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 117 | 54 | `ca50af3bae08dc84e15e255d9d200c18609db9d59c80fb374d54f55d62d7156b` |
| Lex.Treaties | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 157 | 122 | `2b093ac90778b723bc83b141421721997c4c554c8c29a3ae4e6593b8abf3950b` |
| Lex.TwoLawDominance | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 62 | 43 | `ef5a819ea86101075479a8de2a8b2630214d5bd229c8bce3c7c6763af933acb6` |
| Lex.TwoRow | m21 | Apple M2 Ultra | PASS | PASS (3.4 s, 2 warnings) | PASS | PASS | 24 | 18 | `15f7c261eaa5fc63062a70288c901d72c05bd702f9d8d758459f3274921ceb8b` |
| Lex.UnequalShifts | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 4 warnings) | PASS | PASS | 32 | 29 | `5c7372074690d2cd103d5c3ed6c2071ef7ea01004be8734732b2a303375bdc21` |
| Lex.UniformHorizon | m11 | Apple M1 Max | PASS | PASS (4.2 s, 0 warnings) | PASS | PASS | 38 | 25 | `b2db32ccc08f376b7c01af666d8f0a31e8d3e2903c06febd3298072c7f344ee9` |
| Lex.UnionJoinTable | m42 | Apple M4 Pro | PASS | PASS (2.7 s, 0 warnings) | PASS | PASS | 19 | 19 | `ff46329bec3a04c9e8281c7fc661edee963f38fa86a75a4abd859fcf7104032c` |
| Lex.Unverifiable | m41 | Apple M4 Pro | PASS | PASS (3.8 s, 0 warnings) | PASS | PASS | 254 | 113 | `b376862516601499b52fb81fe9c03602cf60cebc3f72c5db37d48a97314b6685` |
| Lex.Utilities | m42 | Apple M4 Pro | PASS | PASS (2.9 s, 0 warnings) | PASS | PASS | 96 | 81 | `4a4eca907f9b019e035c84699ce2789109e112bb75afe3b48df1bba479b3eba9` |
| Lex.V156Gain | m21 | Apple M2 Ultra | PASS | PASS (3.7 s, 10 warnings) | PASS | PASS | 78 | 54 | `a78d2663736f39eafa466bf5fe0a29429a8a383acc0760409c94e590bcbc77ee` |
| Lex.VeilAnimals | m42 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 66 | 45 | `74f4ec59f4785a32ef3d7e50b534bab1997c0f83e97154f09af23ef9e0875b0e` |
| Lex.VeilCheck | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 41 | 29 | `b78cb3c53b320242ed0fe5d519e577814f109692cf084663c93df05457109641` |
| Lex.VeilChoices | m11 | Apple M1 Max | PASS | PASS (4.0 s, 0 warnings) | PASS | PASS | 90 | 41 | `56e8b779295dd6f21f54b2683b79edec138676a8f5710bdf81df0ebbfaf0c5d5` |
| Lex.VeilRanked | m22 | Apple M2 Ultra | PASS | PASS (3.7 s, 0 warnings) | PASS | PASS | 43 | 38 | `9004884981b0812d5283447cdad0277ec6b5eb6b102e744ae48f05a98ec0cce3` |
| Lex.VeilRobust | m41 | Apple M4 Pro | PASS | PASS (3.0 s, 0 warnings) | PASS | PASS | 81 | 62 | `1957b75f492f0f2f417ac8080378371bfd9c65e941a86defa4ae16e2eecb1383` |
| Lex.VotingMath | m12 | Apple M1 Max | PASS | PASS (8.4 s, 0 warnings) | PASS | PASS | 149 | 109 | `8fe37e139ff3fe88ed2c505ee0a165e6936e02740244bb00ecc30ae6566ae93c` |
| Lex.WarLaw | m12 | Apple M1 Max | PASS | PASS (4.1 s, 0 warnings) | PASS | PASS | 94 | 78 | `feab0c264424ca396b77debbd630df0deb4d4bbf9854600a17d1ac8d606577a2` |
| Lex.WeightedSupermajority | m22 | Apple M2 Ultra | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 184 | 138 | `5319fff72340326035c154e210982a97c6f0a8643126a122f11d9d37801b14a3` |
| Lex.WeightedVoting | m41 | Apple M4 Pro | PASS | PASS (3.3 s, 0 warnings) | PASS | PASS | 285 | 207 | `ba2308800552fec0e0d4d3e56cc86aa08e0313ab2840b7fd452204a23d2a80e9` |
| Lex.WelfareExclusions | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 6 warnings) | PASS | PASS | 102 | 59 | `bae52737d00022b36ad0faec16e1c424c151565b897b8412bf67ba7728d3acaf` |
| Lex.WelfareExclusionsII | m22 | Apple M2 Ultra | PASS | PASS (3.9 s, 3 warnings) | PASS | PASS | 16 | 14 | `c88ee4a0b66aa177625bd0cf0460307754a9438e068724b8292699e4172cb62c` |
| Lex.WithinRules | m22 | Apple M2 Ultra | PASS | PASS (3.6 s, 0 warnings) | PASS | PASS | 76 | 60 | `00b13b609025f44d88cbb09be4052bc97fa514f5cd5d4cfbc78635a5841b917e` |
| Lex.Witnesses | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 0 | 0 | `2c74fb9d8ad646f25ac0e7ad746e5c168bb9cf2b8880cbff8f1ee44b8f49b373` |
| Lex.WitnessesA | m11 | Apple M1 Max | PASS | PASS (3.8 s, 2 warnings) | PASS | PASS | 65 | 61 | `3cb569fd53ce0f2a59b8989690077007945ad54b075e171f0a168a9e6750bc87` |
| Lex.WitnessesB | m22 | Apple M2 Ultra | PASS | PASS (4.1 s, 4 warnings) | PASS | PASS | 98 | 85 | `fdb55643deba832381270b08065a4710073dec47f778f1aaf7a89bffb0c53a7d` |
| Lex.WitnessesC | m41 | Apple M4 Pro | PASS | PASS (4.3 s, 0 warnings) | PASS | PASS | 99 | 90 | `2c936d16a4d0052c67b102e56d78ef7434227af71bd82e8dce2f93a11bf1346f` |
| Lex.WitnessesD | m11 | Apple M1 Max | PASS | PASS (4.4 s, 2 warnings) | PASS | PASS | 70 | 66 | `2bcf8b14784bbf33c89c0d491cbcf0364042242f98e857e63e5d40bf430fecfa` |
| Lex.WitnessesE | m12 | Apple M1 Max | PASS | PASS (3.9 s, 0 warnings) | PASS | PASS | 60 | 54 | `b16030a78d90c7f3b2c175cb50b15c1c54ba97e36d782a877bb98417018c7fe2` |
| Lex.WorldPilot | m22 | Apple M2 Ultra | PASS | PASS (3.4 s, 0 warnings) | PASS | PASS | 21 | 20 | `f3fed5b1b4de69866e64cb1f4f9958cb8ed762232732830084f35137c63a5ff1` |
| Lex.WorldStructure | m22 | Apple M2 Ultra | PASS | PASS (53.1 s, 6 warnings) | PASS | PASS | 192 | 123 | `ae095c03e9a50d1860d6220af9fd21b751523d24b99d44a75bc11fb335b235ce` |
| Lex.Worlds | m22 | Apple M2 Ultra | PASS | PASS (8.6 s, 2 warnings) | PASS | PASS | 650 | 560 | `7b9e8c9e6255c9978ca38565a5d277915b13df9d5fd63511b5b5fcfb8c00c309` |
| Lex.WrongfulConvictions | m42 | Apple M4 Pro | PASS | PASS (2.5 s, 0 warnings) | PASS | PASS | 15 | 13 | `942d5a16800827edb3dd447c8bfd1b0835fc9300a4821f211bb5da5649a26cb2` |

## Release 20

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 831 modules of `Lex/` as released in release 20 on the branch `v2` (git tree of `Lex/`: `db2835fe2026564e70eea50abda6659e99960380`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 19. None of release 19's 723 modules is removed (48 are changed); 108 are added.
- The source: the same modules with their comments and under their working names (16 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 831 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 16 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, by name (the renamed modules' names mapped), kind, and a structural hash of its statement and of its proof or value: 70,571 distinct declarations, 0 differ in statement or proof, 0 only in the source, 0 only in the release. Two generated equation lemmas (`Contract.odTests.eq_1`, `MinCascade.undom.eq_1`), identical in statement and proof, are recorded under a different module in the two builds: such lemmas are made by whichever module first asks for them.
- Axioms used, over every declaration of the release and everything it depends on: propext, Classical.choice, Quot.sound; no other.
- Release 20 in all: 831 modules, 70,736 declarations (47617 theorem, 20879 def, 940 ctor, 647 inductive, 647 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 21

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 842 modules of `Lex/` as released in release 21 on the branch `v2` (git tree of `Lex/`: `ae6beb2fc0bbe4563bceda130096edabdde17c21`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 20. Of release 20's 831 modules, 9 are renamed and none is otherwise removed (24 are changed); 11 are added.
- Renamed (module and namespace): `Lex.Review4.Inheritance` → `Lex.InheritanceNotPareto`; `Lex.Review4.RestrictedTrial` → `Lex.RestrictedTrial`; `Lex.Review4.Threshold` → `Lex.ThresholdTies`; `Lex.Review5` → `Lex.PenalOrdersChildSupport`; `Lex.Review6` → `Lex.CivilExactConditions`; `Lex.Review7` → `Lex.DisclosureBoundedTransfers`; `Lex.Step1Rerun` → `Lex.Step1VeiledVerdicts`; `Lex.Step1RerunAW` → `Lex.Step1VeiledVerdictsAW`; `Lex.WorldPilot` → `Lex.WorldHeadlines`.
- The source: the same modules with their comments and under their working names (25 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 842 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 25 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 71,808 copies (71,641 distinct declarations) matched, all of the 71,808 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 21 in all: 842 modules, 71,808 declarations (48422 theorem, 21140 def, 942 ctor, 649 inductive, 649 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 22

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 850 modules of `Lex/` as released in release 22 on the branch `v2` (git tree of `Lex/`: `3e064708e172512c2c697b3d42655c8b91a5a633`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 21. Of release 21's 842 modules none is removed or renamed (0 are changed); 8 are added.
- The source: the same modules with their comments and under their working names (25 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 850 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 25 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 72,306 copies (72,139 distinct declarations) matched, all of the 72,306 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 22 in all: 850 modules, 72,306 declarations (48779 theorem, 21278 def, 943 ctor, 650 inductive, 650 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 23

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 851 modules of `Lex/` as released in release 23 on the branch `v2` (git tree of `Lex/`: `c6beaecb8928fb32efe444b8c4df5899a224e82a`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 22. Of release 22's 850 modules none is removed or renamed (0 are changed); 1 is added.
- The source: the same modules with their comments and under their working names (25 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 851 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 25 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 72,360 copies (72,193 distinct declarations) matched, all of the 72,360 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 23 in all: 851 modules, 72,360 declarations (48818 theorem, 21293 def, 943 ctor, 650 inductive, 650 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 24

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 884 modules of `Lex/` as released in release 24 on the branch `v2` (git tree of `Lex/`: `f36a9d72c1419655c82a748ea1765a4e14596acb`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 23. Of release 23's 851 modules none is removed or renamed (0 are changed); 33 are added.
- The source: the same modules with their comments and under their working names (33 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 884 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 33 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 73,863 copies (73,693 distinct declarations) matched, all of the 73,863 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 24 in all: 884 modules, 73,863 declarations (50035 theorem, 21564 def, 950 ctor, 654 inductive, 654 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 25

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 893 modules of `Lex/` as released in release 25 on the branch `v2` (git tree of `Lex/`: `98dd8b5574f2e7d10f69e755a096ae0418184355`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 24. Of release 24's 884 modules none is removed or renamed (0 are changed); 9 are added.
- The source: the same modules with their comments and under their working names (34 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 893 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 34 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 74,534 copies (74,362 distinct declarations) matched, all of the 74,534 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 25 in all: 893 modules, 74,534 declarations (50522 theorem, 21732 def, 958 ctor, 658 inductive, 658 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 26

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 895 modules of `Lex/` as released in release 26 on the branch `v2` (git tree of `Lex/`: `39040de2e30d18ef1961b16a3f0b121956255dc5`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 25. Of release 25's 893 modules none is removed or renamed (0 are changed); 2 are added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 895 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 74,693 copies (74,521 distinct declarations) matched, all of the 74,693 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 26 in all: 895 modules, 74,693 declarations (50647 theorem, 21763 def, 959 ctor, 659 inductive, 659 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 27

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 896 modules of `Lex/` as released in release 27 on the branch `v2` (git tree of `Lex/`: `7a282f209767762a09be4a63f767212c70779d0f`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 26. Of release 26's 895 modules none is removed or renamed; 1 is changed (`Lex.AbsentShareSplit`: four declarations renamed, statements and proofs unchanged); 1 is added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 896 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 74,703 copies (74,531 distinct declarations) matched, all of the 74,703 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 27 in all: 896 modules, 74,703 declarations (50657 theorem, 21763 def, 959 ctor, 659 inductive, 659 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 28

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 950 modules of `Lex/` as released in release 28 on the branch `v2` (git tree of `Lex/`: `4a920cc352c8c50471c13755588ce730da18bc74`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 27. Of release 27's 896 modules none is removed or renamed; 21 are changed (the admitted range of the cost of public funds starts at 103/100 instead of 11/10; no declaration removed or renamed); 54 are added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 950 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 75,237 copies (75,062 distinct declarations) matched, all of the 75,237 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 28 in all: 950 modules, 75,237 declarations (51080 theorem, 21863 def, 964 ctor, 662 inductive, 662 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 29

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 952 modules of `Lex/` as released in release 29 on the branch `v2` (git tree of `Lex/`: `0bc70f15f5d46dd5b3b593bd0bd2026f8ee4479b`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 28. Of release 28's 950 modules none is removed or renamed; 124 are changed (who is alike in the equal-rights test, and the law a curtailment is compared with in the freedom test; no declaration written in the source removed or renamed); 2 are added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 952 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 75,586 copies (75,409 distinct declarations) matched, all of the 75,586 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 29 in all: 952 modules, 75,586 declarations (51366 theorem, 21914 def, 968 ctor, 666 inductive, 666 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 30

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 956 modules of `Lex/` as released in release 30 on the branch `v2` (git tree of `Lex/`: `420f299526e817cf59945aa61c3a5a18ff9b03f7`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 29. Of release 29's 952 modules none is changed, removed or renamed, and every compiled declaration of release 29 is unchanged; 4 are added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 956 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 75,808 copies (75,631 distinct declarations) matched, all of the 75,808 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 30 in all: 956 modules, 75,808 declarations (51551 theorem, 21942 def, 971 ctor, 669 inductive, 669 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 31

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 962 modules of `Lex/` as released in release 31 on the branch `v2` (git tree of `Lex/`: `e440d98d759f387ff2832dfad9b6c363934510ad`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 30. Of release 30's 956 modules none is changed, removed or renamed, and every compiled declaration of release 30 is unchanged; 6 are added.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 962 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M2 Ultra), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 76,059 copies (75,881 distinct declarations) matched, all of the 76,059 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 31 in all: 962 modules, 76,059 declarations (51762 theorem, 21976 def, 973 ctor, 671 inductive, 671 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 32

**Verdict: compiled on one Mac, declarations identical to a fleet-verified source**

- What: the 1016 modules of `Lex/` as released in release 32 on the branch `v2` (git tree of `Lex/`: `7fb4ce02ac12ecaa2247fb0c78986ea6e2f0840b`), with `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` unchanged from release 31. Of release 31's 962 modules 89 have another source, and none is removed or renamed; 54 are added.
- Against release 31: each of its 76,059 compiled declarations is in release 32 unchanged (75,267), or is listed in `changes_31_32.tsv` with its reason (792: 453 part, 109 same text, 64 proof, 58 test, 40 generated, 34 condition, 11 definition, 9 weight, 6 alias, 5 statement, 3 removed). "proof" is a theorem with the same statement and another proof, and "same text" one that has another proof too, its statement speaking of a changed definition; "part" and "generated" are fields, constructors and lemmas that the compiler makes for a changed definition. "alias" is another name of a restated declaration. The list has 1,416 rows more, of declarations whose own compiled term is the same: 1,342 "same text" (the statement or value speaks of a changed definition), and 74 definitions and models of which only a part, or a lemma they use, changed.
- The source: the same modules with their comments and under their working names (35 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac): verdict VERIFIED, 1016 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 35 modules renamed. Compiled on one Mac (Apple M4 Pro), every module with `lean`, Lean 4.36.0 and mathlib v4.36.0: 0 errors, no `sorry`.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 79,904 copies (79,725 distinct declarations) matched, all of the 79,904 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 32 in all: 1016 modules, 79,904 declarations (54444 theorem, 22903 def, 1097 ctor, 727 inductive, 727 rec, 6 opaque), as the audit of the verified source counted them module by module.

## Release 33

**Verdict: the Lean files are those of release 32; nothing was compiled again**

- What: the 1016 modules of `Lex/` as released in release 33 on the branch `v2` (git tree of `Lex/`: `7fb4ce02ac12ecaa2247fb0c78986ea6e2f0840b`, the tree of release 32), with `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `audit/` and `scripts/` unchanged from release 32. No module is added, changed, removed or renamed.
- The records of release 32 above are records of these files: the build, the comparison with the verified source, the axioms used and the counts (79,904 declarations). `SHA256SUMS` lists every file, so that each can be compared with release 32's.

## Release 34

**Verdict: declarations identical to a fleet-verified source; 287 modules verified in the released text itself, 1,164 with their comments and compiled once more without them**

- What: the 1,451 modules of `Lex/` as released in release 34 on the branch `v2` (git tree of `Lex/`: `9a571d4a66adcc407659b38b5725dd6e5288c6dd`), with `lake-manifest.json` and `lean-toolchain` unchanged from release 33 and `lakefile.toml` unchanged but for its description, on which nothing compiled depends. Of release 33's 1,016 modules 41 have another source, and none is removed or renamed; 435 are added.
- Against release 33: each of its 79,904 compiled declarations is in release 34 unchanged (79,766), or is listed in `changes_33_34.tsv` with its reason (138: 38 generated, 31 companion, 27 clause, 14 part, 8 removed, 7 annex, 7 statement, 6 proof). "clause" is a clause of an article that now states its sentence, "companion" a theorem about such a clause, "annex" a statement of the annex now written out, "proof" a theorem with the same statement and another proof; "part" and "generated" are fields and lemmas that the compiler makes for a changed definition. The list has 2 rows more, of declarations whose own compiled term is the same: 1 "annex" (written out, with a generated part that differs); 1 "statement" (a structure of which one field asks less).
- The source: the same modules, 1,164 of them with their comments (38 modules have other names there), verified by the procedure of release 19 (scan, compile, axiom audit, `leanchecker`; each module once, on one Mac; negative controls caught on each Mac; a module whose source and imports are those of an earlier verified run keeps that run's record): verdict VERIFIED, 1,451 modules.
- The release: comments and docstrings removed by a lexer (string literals recognised), the 38 modules renamed. For 287 modules the released text is byte for byte the text that was verified. The other 1,164 were compiled once more in the released text, on one Mac each, with `lean`, Lean 4.36.0 and mathlib v4.36.0, from the compiled files of the modules they import: 0 errors, no `sorry`. The Macs: Apple M1 Max, Apple M2 Ultra, Apple M4 Pro. All compiled files of the released text were then loaded together.
- The comparison: every compiled declaration of the release against the verified source's, from the compiled `.olean` files of both, by name (the renamed modules' names mapped, inside the terms too), kind, and a structural hash of its statement and of its proof or value. Each module's copy is compared, so a constant two modules record (a generated equation lemma) is compared twice: 95,683 copies (95,480 distinct declarations) matched, all of the 95,683 the audit of the source counts; 0 differ in statement or proof, 0 only in the source, 0 only in the release.
- Axioms used, over every declaration of the release and everything it depends on (a walk over the terms): propext, Classical.choice, Quot.sound; no other.
- Release 34 in all: 1,451 modules, 95,683 declarations (66,770 theorem, 25,929 def, 1,322 ctor, 827 inductive, 827 rec, 8 opaque), as the audit of the verified source counted them module by module.
