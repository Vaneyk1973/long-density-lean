import DPBoundsB13
import JoinDataB13
import ScaleLeafB13_0000
import ScaleLeafB13_0004
import ScaleLeafB13_0008
import ScaleLeafB13_0012
import ScaleLeafB13_0016
import ScaleLeafB13_0020
import ScaleLeafB13_0024
import ScaleLeafB13_0028
import ScaleLeafB13_0032
import ScaleLeafB13_0036
import ScaleLeafB13_0040
import ScaleLeafB13_0044
import ScaleLeafB13_0048
import ScaleLeafB13_0052
import ScaleLeafB13_0056
import ScaleLeafB13_0060
import ScaleLeafB13_0064
import ScaleLeafB13_0068
import ScaleLeafB13_0072
import ScaleLeafB13_0076
import ScaleLeafB13_0080
import ScaleLeafB13_0084
import ScaleLeafB13_0088
import ScaleLeafB13_0092
import ScaleLeafB13_0096
import ScaleLeafB13_0100
import ScaleLeafB13_0104
import ScaleLeafB13_0108
import ScaleLeafB13_0112
import ScaleLeafB13_0116
import ScaleLeafB13_0120
import ScaleLeafB13_0124
import ScaleLeafB13_0128
import ScaleLeafB13_0132
import ScaleLeafB13_0136
import ScaleLeafB13_0140
import ScaleLeafB13_0144
import ScaleLeafB13_0148
import ScaleLeafB13_0152
import ScaleLeafB13_0156
import ScaleLeafB13_0160
import ScaleLeafB13_0164
import ScaleLeafB13_0168
import ScaleLeafB13_0172
import ScaleLeafB13_0176
import ScaleLeafB13_0180
import ScaleLeafB13_0184
import ScaleLeafB13_0188
import ScaleLeafB13_0192
import ScaleLeafB13_0196
import ScaleLeafB13_0200
import ScaleLeafB13_0204
import ScaleLeafB13_0208
import ScaleLeafB13_0212
import ScaleLeafB13_0216
import ScaleLeafB13_0220
import ScaleLeafB13_0224
import ScaleLeafB13_0228
import ScaleLeafB13_0232
import ScaleLeafB13_0236
import ScaleLeafB13_0240
import ScaleLeafB13_0244
import ScaleLeafB13_0248
import ScaleLeafB13_0252
import ScaleLeafB13_0256
import ScaleLeafB13_0260
import ScaleLeafB13_0264
import ScaleLeafB13_0268
import ScaleLeafB13_0272
import ScaleLeafB13_0276
import ScaleLeafB13_0280
import ScaleLeafB13_0284
import ScaleLeafB13_0288
import ScaleLeafB13_0292
import ScaleLeafB13_0296
import ScaleLeafB13_0300
import ScaleLeafB13_0304
import ScaleLeafB13_0308
import ScaleLeafB13_0312
import ScaleLeafB13_0316
import ScaleLeafB13_0320
import ScaleLeafB13_0324
import ScaleLeafB13_0328
import ScaleLeafB13_0332
import ScaleLeafB13_0336
import ScaleLeafB13_0340
import ScaleLeafB13_0344
import ScaleLeafB13_0348
import ScaleLeafB13_0352
import ScaleLeafB13_0356
import ScaleLeafB13_0360
import ScaleLeafB13_0364
import ScaleLeafB13_0368
import ScaleLeafB13_0372
import ScaleLeafB13_0376
import ScaleLeafB13_0380
import ScaleLeafB13_0384
import ScaleLeafB13_0388
import ScaleLeafB13_0392
import ScaleLeafB13_0396
import ScaleLeafB13_0400
import ScaleLeafB13_0404
import ScaleLeafB13_0408
import ScaleLeafB13_0412
import ScaleLeafB13_0416
import ScaleLeafB13_0420
import ScaleLeafB13_0424
import ScaleLeafB13_0428
import ScaleLeafB13_0432

open LongReplay

namespace Frankl.Literature.LongAudit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem capB13 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B13 ((1 : ℝ) / 3) ((2 : ℝ) / 3) ((1 : ℝ) / 4) ((1 : ℝ) / 100) 6
    (joinGrid zsB13 384)
    real_B13_0000
    real_B13_0001
    real_B13_0002
    real_B13_0003
    real_B13_0004
    real_B13_0005
    real_B13_0006
    real_B13_0007
    real_B13_0008
    real_B13_0009
    real_B13_0010
    real_B13_0011
    real_B13_0012
    real_B13_0013
    real_B13_0014
    real_B13_0015
    real_B13_0016
    real_B13_0017
    real_B13_0018
    real_B13_0019
    real_B13_0020
    real_B13_0021
    real_B13_0022
    real_B13_0023
    real_B13_0024
    real_B13_0025
    real_B13_0026
    real_B13_0027
    real_B13_0028
    real_B13_0029
    real_B13_0030
    real_B13_0031
    real_B13_0032
    real_B13_0033
    real_B13_0034
    real_B13_0035
    real_B13_0036
    real_B13_0037
    real_B13_0038
    real_B13_0039
    real_B13_0040
    real_B13_0041
    real_B13_0042
    real_B13_0043
    real_B13_0044
    real_B13_0045
    real_B13_0046
    real_B13_0047
    real_B13_0048
    real_B13_0049
    real_B13_0050
    real_B13_0051
    real_B13_0052
    real_B13_0053
    real_B13_0054
    real_B13_0055
    real_B13_0056
    real_B13_0057
    real_B13_0058
    real_B13_0059
    real_B13_0060
    real_B13_0061
    real_B13_0062
    real_B13_0063
    real_B13_0064
    real_B13_0065
    real_B13_0066
    real_B13_0067
    real_B13_0068
    real_B13_0069
    real_B13_0070
    real_B13_0071
    real_B13_0072
    real_B13_0073
    real_B13_0074
    real_B13_0075
    real_B13_0076
    real_B13_0077
    real_B13_0078
    real_B13_0079
    real_B13_0080
    real_B13_0081
    real_B13_0082
    real_B13_0083
    real_B13_0084
    real_B13_0085
    real_B13_0086
    real_B13_0087
    real_B13_0088
    real_B13_0089
    real_B13_0090
    real_B13_0091
    real_B13_0092
    real_B13_0093
    real_B13_0094
    real_B13_0095
    real_B13_0096
    real_B13_0097
    real_B13_0098
    real_B13_0099
    real_B13_0100
    real_B13_0101
    real_B13_0102
    real_B13_0103
    real_B13_0104
    real_B13_0105
    real_B13_0106
    real_B13_0107
    real_B13_0108
    real_B13_0109
    real_B13_0110
    real_B13_0111
    real_B13_0112
    real_B13_0113
    real_B13_0114
    real_B13_0115
    real_B13_0116
    real_B13_0117
    real_B13_0118
    real_B13_0119
    real_B13_0120
    real_B13_0121
    real_B13_0122
    real_B13_0123
    real_B13_0124
    real_B13_0125
    real_B13_0126
    real_B13_0127
    real_B13_0128
    real_B13_0129
    real_B13_0130
    real_B13_0131
    real_B13_0132
    real_B13_0133
    real_B13_0134
    real_B13_0135
    real_B13_0136
    real_B13_0137
    real_B13_0138
    real_B13_0139
    real_B13_0140
    real_B13_0141
    real_B13_0142
    real_B13_0143
    real_B13_0144
    real_B13_0145
    real_B13_0146
    real_B13_0147
    real_B13_0148
    real_B13_0149
    real_B13_0150
    real_B13_0151
    real_B13_0152
    real_B13_0153
    real_B13_0154
    real_B13_0155
    real_B13_0156
    real_B13_0157
    real_B13_0158
    real_B13_0159
    real_B13_0160
    real_B13_0161
    real_B13_0162
    real_B13_0163
    real_B13_0164
    real_B13_0165
    real_B13_0166
    real_B13_0167
    real_B13_0168
    real_B13_0169
    real_B13_0170
    real_B13_0171
    real_B13_0172
    real_B13_0173
    real_B13_0174
    real_B13_0175
    real_B13_0176
    real_B13_0177
    real_B13_0178
    real_B13_0179
    real_B13_0180
    real_B13_0181
    real_B13_0182
    real_B13_0183
    real_B13_0184
    real_B13_0185
    real_B13_0186
    real_B13_0187
    real_B13_0188
    real_B13_0189
    real_B13_0190
    real_B13_0191
    real_B13_0192
    real_B13_0193
    real_B13_0194
    real_B13_0195
    real_B13_0196
    real_B13_0197
    real_B13_0198
    real_B13_0199
    real_B13_0200
    real_B13_0201
    real_B13_0202
    real_B13_0203
    real_B13_0204
    real_B13_0205
    real_B13_0206
    real_B13_0207
    real_B13_0208
    real_B13_0209
    real_B13_0210
    real_B13_0211
    real_B13_0212
    real_B13_0213
    real_B13_0214
    real_B13_0215
    real_B13_0216
    real_B13_0217
    real_B13_0218
    real_B13_0219
    real_B13_0220
    real_B13_0221
    real_B13_0222
    real_B13_0223
    real_B13_0224
    real_B13_0225
    real_B13_0226
    real_B13_0227
    real_B13_0228
    real_B13_0229
    real_B13_0230
    real_B13_0231
    real_B13_0232
    real_B13_0233
    real_B13_0234
    real_B13_0235
    real_B13_0236
    real_B13_0237
    real_B13_0238
    real_B13_0239
    real_B13_0240
    real_B13_0241
    real_B13_0242
    real_B13_0243
    real_B13_0244
    real_B13_0245
    real_B13_0246
    real_B13_0247
    real_B13_0248
    real_B13_0249
    real_B13_0250
    real_B13_0251
    real_B13_0252
    real_B13_0253
    real_B13_0254
    real_B13_0255
    real_B13_0256
    real_B13_0257
    real_B13_0258
    real_B13_0259
    real_B13_0260
    real_B13_0261
    real_B13_0262
    real_B13_0263
    real_B13_0264
    real_B13_0265
    real_B13_0266
    real_B13_0267
    real_B13_0268
    real_B13_0269
    real_B13_0270
    real_B13_0271
    real_B13_0272
    real_B13_0273
    real_B13_0274
    real_B13_0275
    real_B13_0276
    real_B13_0277
    real_B13_0278
    real_B13_0279
    real_B13_0280
    real_B13_0281
    real_B13_0282
    real_B13_0283
    real_B13_0284
    real_B13_0285
    real_B13_0286
    real_B13_0287
    real_B13_0288
    real_B13_0289
    real_B13_0290
    real_B13_0291
    real_B13_0292
    real_B13_0293
    real_B13_0294
    real_B13_0295
    real_B13_0296
    real_B13_0297
    real_B13_0298
    real_B13_0299
    real_B13_0300
    real_B13_0301
    real_B13_0302
    real_B13_0303
    real_B13_0304
    real_B13_0305
    real_B13_0306
    real_B13_0307
    real_B13_0308
    real_B13_0309
    real_B13_0310
    real_B13_0311
    real_B13_0312
    real_B13_0313
    real_B13_0314
    real_B13_0315
    real_B13_0316
    real_B13_0317
    real_B13_0318
    real_B13_0319
    real_B13_0320
    real_B13_0321
    real_B13_0322
    real_B13_0323
    real_B13_0324
    real_B13_0325
    real_B13_0326
    real_B13_0327
    real_B13_0328
    real_B13_0329
    real_B13_0330
    real_B13_0331
    real_B13_0332
    real_B13_0333
    real_B13_0334
    real_B13_0335
    real_B13_0336
    real_B13_0337
    real_B13_0338
    real_B13_0339
    real_B13_0340
    real_B13_0341
    real_B13_0342
    real_B13_0343
    real_B13_0344
    real_B13_0345
    real_B13_0346
    real_B13_0347
    real_B13_0348
    real_B13_0349
    real_B13_0350
    real_B13_0351
    real_B13_0352
    real_B13_0353
    real_B13_0354
    real_B13_0355
    real_B13_0356
    real_B13_0357
    real_B13_0358
    real_B13_0359
    real_B13_0360
    real_B13_0361
    real_B13_0362
    real_B13_0363
    real_B13_0364
    real_B13_0365
    real_B13_0366
    real_B13_0367
    real_B13_0368
    real_B13_0369
    real_B13_0370
    real_B13_0371
    real_B13_0372
    real_B13_0373
    real_B13_0374
    real_B13_0375
    real_B13_0376
    real_B13_0377
    real_B13_0378
    real_B13_0379
    real_B13_0380
    real_B13_0381
    real_B13_0382
    real_B13_0383
    real_B13_0384
    real_B13_0385
    real_B13_0386
    real_B13_0387
    real_B13_0388
    real_B13_0389
    real_B13_0390
    real_B13_0391
    real_B13_0392
    real_B13_0393
    real_B13_0394
    real_B13_0395
    real_B13_0396
    real_B13_0397
    real_B13_0398
    real_B13_0399
    real_B13_0400
    real_B13_0401
    real_B13_0402
    real_B13_0403
    real_B13_0404
    real_B13_0405
    real_B13_0406
    real_B13_0407
    real_B13_0408
    real_B13_0409
    real_B13_0410
    real_B13_0411
    real_B13_0412
    real_B13_0413
    real_B13_0414
    real_B13_0415
    real_B13_0416
    real_B13_0417
    real_B13_0418
    real_B13_0419
    real_B13_0420
    real_B13_0421
    real_B13_0422
    real_B13_0423
    real_B13_0424
    real_B13_0425
    real_B13_0426
    real_B13_0427
    real_B13_0428
    real_B13_0429
    real_B13_0430
    real_B13_0431
    real_B13_0432
    real_B13_0433
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB13 hTree

end Frankl.Literature.LongAudit
