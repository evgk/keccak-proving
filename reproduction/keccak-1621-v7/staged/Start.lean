-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
-- Connect the four checked 551-bit panels in the 1,616 certificate
-- to the 457-bit panel interface used by the 1,621 argument.
import Candidate
import CheckpointBase

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 16384
set_option Elab.async false

namespace Reuse
def retain : List Nat := [17, 34, 50, 65, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550]

def chunks : List (List Nat × Nat) := eval% B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.moves retain 10
def routes := B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.expandMoves chunks
def trim := B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.select routes 457

theorem sameTile (t : Nat) :
    B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.ParallelStream.compress t = B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.ParallelStream.compress t := by
  rfl

def wire (k : Nat) :=
  B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.MomentComposition.routeIndex routes k
def ok (k : Nat) :=
  decide (wire k < 551) &&
  (B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.MomentComposition.routeIndex B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.shortRoutes (wire k) ==
     B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.MomentComposition.routeIndex B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.shortRoutes k)

theorem wiring : ∀ j : Fin 457, ok j.val = true := by decide +kernel

theorem select_eq (w : Nat) :
    trim (B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.select B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.shortRoutes 551 w) =
    B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.select B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.shortRoutes 457 w := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases h : k < 457
  · have t := wiring ⟨k,h⟩
    change ok k = true at t
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
    unfold wire at t
    rw [trim,B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.readSelect _ _ _ _ h,B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.readSelect _ _ _ _ h]
    rw [B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.readSelect _ _ _ _ t.1, t.2]
  · have le : 2^457 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have left : ∀ v, trim v < 2^457 := fun v => B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.narrow _ _ _
    have right : B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.select B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.shortRoutes 457 w < 2^457 := by
      unfold B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.select
      rw [Nat.one_shiftLeft]
      exact Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide : 0<1))
    rw [Nat.testBit_lt_two_pow ((left _).trans_le le), Nat.testBit_lt_two_pow (right.trans_le le)]

theorem sameColumn (a : Nat) (i : Fin 1600) :
    trim (B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.panels B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.ParallelStream.compress a i) =
    B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.panels B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.ParallelStream.compress a i := by
  rw [show B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.ParallelStream.compress = B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.ParallelStream.compress from funext sameTile]
  unfold B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.panels B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.slab B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.panels B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.slab
  dsimp only
  rw [select_eq]
  rfl

def shortData (a i : Nat) := trim (B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.allData a i)
theorem initial : B_a12653cb5165ff2bb02305761edeb8d56354e79d82a78a7d20a50b084acb0979.Slabs.Good 0 4 shortData := by
  intro a h i
  unfold shortData
  rw [B_e662fcc6adf8cd87a2239bc145d9d5ba0b8d1f5389e73140990cfd941f5b5dfe.Slabs.good a h i, sameColumn]

#print axioms initial
end Reuse
