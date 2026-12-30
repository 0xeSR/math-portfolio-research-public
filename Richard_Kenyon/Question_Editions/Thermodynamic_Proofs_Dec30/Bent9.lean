import TrimerFrameBase
open TrimerFrame
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def witness9 : List Tile := [(0, 1, 9), (7, 8, 16), (17, 25, 26), (5, 6, 14), (15, 23, 24), (3, 4, 12), (2, 10, 11), (13, 21, 22), (18, 19, 27), (20, 28, 29), (34, 35, 43), (44, 52, 53), (32, 33, 41), (42, 50, 51), (30, 31, 40), (36, 37, 45), (61, 62, 70), (71, 79, 80), (59, 60, 68), (69, 77, 78), (63, 64, 72), (46, 54, 55), (65, 73, 74), (38, 39, 47), (56, 57, 66), (48, 49, 58), (67, 75, 76)]
theorem bent9 : cover 9 true (2^81-1) witness9 = true := by decide
#print axioms bent9
