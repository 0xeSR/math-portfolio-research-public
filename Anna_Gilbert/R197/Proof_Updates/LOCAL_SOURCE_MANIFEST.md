# Q2 selected-history formal replay dependencies

All listed sources were locally compiled using Lean 4.33 with warning-as-error and checked with leanchecker; kernel logs are empty on success. Other worker modules use their authoritative root materialization.

Principal endpoints: GilbertQ2GeneratedTableCount.generated_maximal_table_count, GilbertQ2MemoizedAlgorithm.memoized_reachable_iff and memoized_polynomial_bound.

Formal scope: uniform polynomial cardinality and exact maximal reachable semantics for actual memoized finite labelled recurrence, deriving retained witnesses, clipped/unbounded normalized trajectories, mixed centers, local dictionary and pruning internally. Remaining software scope is full global graph-to-elementary schedule concatenation including global cost flags and physical slot relabeling, and machine-checked operation/bit complexity.

| Source | SHA256 | Direct imports |
|---|---|---|
| Q2ActualAtomsBridge.lean | `9ec5df57864da4b069199979db8179e15aab671bb4130dfd67a035c5fb2e1465` | Q2ActualLegal, Q2CenterPrincipal, Q2Centers |
| Q2ActualCenterClosure.lean | `319afc4700fd570279de82d85d69d6f383a53b3f8ba96dcd8da48a0a73aa113d` | Q2GenuineTrace, Q2CenterPrincipal |
| Q2ActualExpansion.lean | `84b1d3ea20c65fe5662c521283c2f52d45e303c7f4da46a22c20e54b994802c0` | Q2JointExpiry, Q2ExceptionalOrigins |
| Q2ActualExtrema.lean | `96b8df1aa18f3d78fd50d9c329daf7881245a12f67b383a2da8b4e96adbba9ed` | Q2ExpansionException |
| Q2ActualJointStay.lean | `136515508712c099122763bbd4c1a33edf4d0c63f922351e3148af27985e0a82` | Q2ActualPrefix |
| Q2ActualLegal.lean | `9a2a7e744ab9639b3044d16cb65bbb5d90acde24bc067628d2323abf8bc6aac0` | Q2ActualJointStay |
| Q2ActualMarkSplit.lean | `135960da969bb4ef52f6df11a9012f0ecf1a67d88b11f1b121570b4a96db8714` | Q2MarkedPhases |
| Q2ActualPrefix.lean | `9470a72b7632929fa280009901a8818b02393fdb99da816b96abc64963164af0` | Q2JointProfileBridge, Q2Disjoint |
| Q2ActualTraceRank.lean | `cc7ec8337d3a11920963a436d1b7427ce5d82ed6ddacca5e41847c5c4ca0b43f` | Q2TimestampBridge |
| Q2CenterFinite.lean | `fcbff385b6d12359f3ee419ad77d9383f9d614c55a1cecc9e811fff6703a3192` | Q2JointPrincipal, Q2LongDictionary |
| Q2CenterPrincipal.lean | `1c6cdb3e63698c9a49ba7a18cd182af774667f3544d6a2ca618a01452997bf9b` | Q2ThresholdDictionary |
| Q2ExceptionalOrigins.lean | `0ae5a79643f34a44e74956e56f55e08e428f1e952d636ffd4b0ec3c8f992a4f9` | Q2JointReplay |
| Q2ExpansionException.lean | `777fe69cff6226a32405eedef1b687f9f3b140fc9f5ef4de92e9dd9f86a82fe5` | Q2ActualExpansion |
| Q2ExtremalReplay.lean | `e57e4f9f27d37c51286fc2f4635cfe4e83f232ee4afb230a116425b5d0b1b47f` | Q2PriorityOrigins |
| Q2FullTraceBridge.lean | `49b8f56842f01a2897db516e7f6f68ad09a786e44c347d9a5534ca7b73704f6a` | Q2TraceOpBridge |
| Q2GeneratedTableCount.lean | `6be44f4cadedb9d697f0e6692e633293b3375f3b76626b811aec103926225d1a` | Q2UniformReachCount, Q2RetainedActual |
| Q2GenuineTrace.lean | `c93359e8f7f7dbb9439354e4369ff4181a045d0455a57d055cbd20eb7719c43a` | Q2ActualAtomsBridge |
| Q2GlobalCount.lean | `deef0f0c191e7b62a531bb3ecadcbcfdefba76710aa070f1bc2885c201965c24` | Q2SignedDictionary |
| Q2IntegratedCount.lean | `9cbfa17b3d8be246d1af34c375c201f137158d982f9d4fa90a8a236e812d282b` | Q2ActualCenterClosure, Q2ActualCount |
| Q2JointExpiry.lean | `53f3824fe486f199474b130d46f81897ef299c611d82024c71fc5b92b64917df` | Q2JointThreshold |
| Q2JointPrincipal.lean | `0403e1fb74c2ad893eb38ddf2055c6548ad4ae9602ae00f5cd5e5ff78d193eb7` | Q2PriorityRecurrence |
| Q2JointProfileBridge.lean | `0f31ea9c59514091edba79f689ff499585e6c5eed98afde3b177115c818c8cc1` | Q2JointStartRank, Q2JointPrincipal |
| Q2JointReplay.lean | `2983bfeb27f2b0084ed7324df3a1a2fe2f8e75e6d4410c8f9691fcc2d1a3b548` | Q2Principal |
| Q2JointStartRank.lean | `03ff68a13f40b52063f7ca6e87e3145fdc6fc4699cacb10b47833bf4778f3c43` | Q2PermutationBridge |
| Q2JointThreshold.lean | `c422e446682da45c54edbed6fc9ed26c4d9317db51ad161af549c4849df17978` | Q2JointReplay |
| Q2LocalConditions.lean | `9fb18f78bea15fd8c2408c0af15faa5291eef13d03b9a4b10178622ff377d3c8` | Q2IntegratedCount |
| Q2LongDictionary.lean | `98f88aaa462e36cb2de51f06a5092e0292e64ddfccab055325b8bf4542d496cb` | Q2TraceDictionary |
| Q2MarkedPhases.lean | `f5615d543b6fdb7ad306d61347ea7e66541d8f06491db28097237faf0aff66b7` | Q2PhaseSegmentation |
| Q2MemoizedAlgorithm.lean | `1d3f55797558572dc0776a73a98ccee9568fd2329635d006739a3ac220211826` | Q2PrunedAlgorithm |
| Q2PermutationBridge.lean | `24919b5569a678dcb5656b4907474b6a5d425735e73b205135559d0d62ad75ca` | Q2FullTraceBridge |
| Q2PhaseSegmentation.lean | `2a776a48c591e21ff17adf84d0e11cd0a54a9d78ec80bc78e8653e02e4e89675` | Q2TraceGlobal |
| Q2Principal.lean | `db812949029a48196afbf18a597f501bf8b6d02732532768a6a291cc17696a10` | Std |
| Q2PriorityOrigins.lean | `4fe5487a1e733abbda706bd504d512cb67dbb24ead128e261c16cbd8292142af` | Q2ActualExtrema |
| Q2PriorityRecurrence.lean | `82cdb3593cc0d192c81ef43beb4b88639954b4b060615835c3ef7ac4a084b898` | Q2ExtremalReplay |
| Q2PrunedAlgorithm.lean | `180f34927a2a7cf1d4f19f2e5bc08afb5cd75e0fac5d17a076670297fd1600c2` | Q2GeneratedTableCount |
| Q2RankClipping.lean | `95231b08961d417cd6f3e317db45267b6b4e4232016536388b0857948a41248f` | Q2PriorityRecurrence, Q2UnclippedBridge |
| Q2Sentinel.lean | `6bc1291cff3eea8852257544cbe16148b156f553e36e613d3a8b1d1a334c3887` | Q2JointReplay |
| Q2SentinelLegal.lean | `2b3e936e33169e03d524c1bbadd1a183811fc9c2a2bb717fc7582719dd94e67b` | Q2Sentinel |
| Q2SignedDictionary.lean | `7ec2f16bcecfc19083312eab624b7ec3b3d995ee1b44da7b1d40cb025a59c7b6` | Q2CenterPrincipal |
| Q2ThresholdDictionary.lean | `8b799cc09c2dd46025c0b4ab8db8cca6994a1a32c7de167aed4aa14d345cc07a` | Q2CenterFinite |
| Q2TimestampBridge.lean | `d956c3943d6b979b264fd28acfb887043ea77de6309c6f5ed88f47a4471d8935` | Q2RankClipping, Q2ChosenTrace |
| Q2TraceDictionary.lean | `b4b7a230beb08e061a2c70fea12b41eb85067697f1275c569a3a8b67527994c8` | Q2Principal |
| Q2TraceGlobal.lean | `79e10dd86f3ebed0f593da176f0b2c9794c3102790dcb8d072deac126fbe0d48` | Std |
| Q2TraceOpBridge.lean | `2863c0acec62647221a5597b9a8c768f16f681f5c808e394dd05beda0511eaf5` | Q2ActualTraceRank |
| Q2UnclippedBridge.lean | `f7abfba4966faaba9a9882568420918b9209bb9560f4b83a70a2324637f1c471` | Q2SentinelLegal |
| Q2UniformReachCount.lean | `24035c6ae268e6e8beebaeb05620ed2a0a0dae4ce95b9759ac061484cfb5b6d0` | Q2ReachTable, Q2UniformCount, Q2LocalConditions |

Authoritative other-lane dependencies: Q2ReachTable.lean (SHA 68054939b1195e0fe688c0382be105b93c00e6645cd871c2c2efee89a41e2c22), Q2RetainedActual.lean (SHA db717daf8c214a9c56d31754fde06dcff6ba944150993ba4e28dd9417cd091b0) with their graph/trace dependencies. Local replay copies differ only by a terminal newline; use root sources.
