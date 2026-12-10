import OMAReductions.R_OeisA228425_conjecture_5_R1_H2_R3

namespace PolygonalPowerResidues
open OeisA228425

private def pairList : Array (ℕ × ℕ) := #[(3,4), (3,6), (3,28), (3,46), (3,52), (3,82), (3,88), (4,7), (4,15), (4,25), (4,27), (4,37), (4,43), (4,63), (4,67), (4,97), (6,25), (6,43), (6,73), (7,10), (7,18), (7,100), (10,15), (10,19), (10,27), (10,37), (10,55), (10,75), (10,79), (10,87), (10,99)]
private def modList : Array ℕ := #[31, 61, 31, 61, 31, 31, 31, 151, 31, 61, 31, 31, 31, 151, 151, 61, 31, 31, 31, 31, 31, 61, 31, 61, 31, 31, 31, 31, 31, 61, 31]
private def picks : Array (Array ℕ) := #[#[13, 10, 2, 4, 8, 1, 6, 3, 5, 1, 3, 2, 4, 1, 3, 1, 2, 2, 1, 2, 1, 9, 4, 3, 1, 4, 2, 3, 1, 8, 2], #[16, 2, 1, 1, 3, 2, 2, 1, 1, 4, 7, 8, 2, 2, 2, 7, 3, 3, 5, 4, 3, 2, 2, 2, 8, 1, 1, 8, 7, 2, 1, 1, 5, 3, 2, 4, 8, 5, 1, 6, 5, 2, 4, 1, 4, 2, 15, 2, 5, 2, 5, 1, 5, 2, 5, 2, 1, 8, 4, 5, 12], #[2, 6, 2, 14, 8, 2, 6, 3, 5, 1, 4, 1, 3, 1, 3, 5, 7, 13, 4, 2, 13, 3, 2, 4, 2, 6, 2, 9, 5, 2, 10], #[1, 7, 1, 3, 3, 9, 7, 3, 1, 18, 10, 2, 4, 2, 1, 1, 3, 1, 4, 2, 2, 2, 1, 5, 1, 1, 3, 3, 2, 4, 2, 1, 3, 2, 4, 5, 3, 1, 11, 1, 3, 1, 1, 4, 9, 1, 4, 2, 5, 10, 6, 2, 3, 8, 7, 1, 15, 2, 1, 1, 4], #[3, 2, 2, 1, 2, 4, 6, 1, 5, 10, 1, 4, 1, 3, 6, 4, 3, 1, 4, 1, 3, 3, 1, 9, 2, 4, 1, 2, 13, 2, 2], #[2, 4, 2, 1, 6, 4, 2, 6, 14, 1, 10, 3, 2, 2, 4, 7, 2, 2, 1, 3, 3, 5, 3, 2, 1, 8, 5, 2, 1, 1, 1], #[1, 5, 2, 16, 8, 4, 6, 6, 3, 6, 3, 7, 3, 3, 7, 3, 5, 3, 10, 4, 7, 1, 4, 2, 6, 2, 1, 11, 2, 2, 4], #[9, 5, 3, 6, 10, 1, 1, 1, 15, 4, 8, 3, 4, 3, 1, 5, 4, 1, 3, 7, 1, 4, 1, 6, 11, 3, 3, 3, 4, 13, 3, 3, 5, 4, 8, 9, 3, 3, 7, 4, 3, 1, 3, 1, 4, 7, 1, 3, 4, 1, 6, 5, 4, 4, 3, 10, 1, 1, 1, 10, 4, 6, 7, 7, 1, 3, 7, 1, 12, 1, 3, 4, 1, 5, 1, 1, 16, 1, 1, 3, 10, 5, 9, 6, 3, 4, 4, 3, 3, 1, 3, 5, 3, 6, 4, 18, 8, 1, 8, 1, 4, 3, 3, 5, 4, 1, 4, 3, 11, 1, 4, 3, 11, 11, 4, 1, 3, 1, 10, 3, 4, 3, 10, 6, 11, 1, 3, 7, 3, 9, 3, 3, 4, 4, 3, 4, 1, 1, 6, 1, 1, 5, 1, 5, 9, 1, 3, 1, 3, 4, 1], #[1, 13, 3, 21, 1, 1, 1, 12, 10, 3, 1, 4, 3, 1, 3, 3, 1, 7, 17, 1, 1, 1, 1, 5, 2, 1, 4, 4, 1, 3, 2], #[2, 2, 1, 1, 3, 4, 5, 9, 14, 1, 26, 3, 9, 1, 6, 7, 6, 2, 1, 4, 3, 6, 2, 3, 6, 2, 4, 4, 2, 3, 1, 6, 2, 2, 5, 1, 6, 4, 5, 1, 7, 2, 6, 3, 6, 1, 1, 11, 3, 1, 2, 1, 9, 1, 2, 2, 1, 2, 1, 3, 1], #[11, 6, 5, 9, 1, 4, 2, 2, 2, 5, 1, 4, 4, 11, 1, 5, 6, 5, 2, 2, 1, 5, 13, 5, 4, 1, 1, 18, 21, 1, 1], #[4, 7, 3, 17, 9, 4, 3, 12, 4, 3, 16, 8, 4, 3, 11, 6, 3, 5, 4, 1, 1, 7, 9, 1, 1, 1, 1, 3, 6, 1, 1], #[7, 2, 4, 1, 1, 1, 1, 3, 3, 8, 2, 6, 9, 1, 3, 2, 1, 3, 2, 2, 3, 7, 6, 2, 1, 11, 6, 1, 6, 4, 3], #[1, 4, 19, 7, 15, 6, 1, 2, 9, 1, 3, 4, 4, 2, 7, 1, 2, 1, 5, 1, 4, 2, 10, 1, 5, 4, 3, 1, 3, 13, 8, 1, 6, 1, 5, 1, 2, 10, 9, 2, 5, 1, 11, 13, 1, 2, 7, 3, 6, 4, 1, 6, 10, 7, 2, 4, 2, 14, 9, 4, 10, 2, 7, 2, 3, 2, 1, 1, 1, 6, 3, 3, 2, 1, 3, 3, 5, 1, 1, 3, 2, 1, 1, 6, 3, 3, 1, 1, 7, 4, 4, 9, 1, 6, 3, 3, 2, 1, 6, 1, 1, 1, 1, 2, 1, 8, 9, 2, 8, 1, 3, 3, 7, 4, 1, 1, 2, 2, 4, 1, 1, 3, 6, 1, 1, 2, 3, 4, 1, 5, 2, 2, 5, 1, 1, 1, 2, 2, 2, 5, 2, 3, 2, 7, 9, 5, 5, 2, 4, 2, 8], #[5, 3, 9, 14, 1, 1, 1, 4, 1, 5, 7, 7, 1, 2, 4, 2, 3, 7, 3, 4, 1, 1, 1, 1, 9, 2, 4, 1, 2, 13, 1, 6, 11, 3, 1, 1, 2, 3, 3, 5, 11, 3, 5, 3, 2, 3, 5, 4, 2, 1, 3, 7, 2, 5, 4, 1, 3, 4, 1, 3, 2, 7, 2, 6, 5, 17, 5, 8, 3, 5, 4, 1, 10, 2, 3, 5, 1, 3, 3, 5, 5, 10, 7, 3, 7, 4, 5, 2, 9, 1, 7, 4, 1, 8, 6, 3, 3, 2, 1, 4, 6, 2, 5, 9, 6, 2, 3, 10, 3, 5, 3, 13, 1, 1, 3, 10, 5, 1, 3, 2, 1, 2, 6, 22, 1, 1, 1, 1, 2, 3, 3, 3, 4, 3, 2, 1, 2, 14, 4, 1, 8, 1, 1, 1, 2, 2, 4, 11, 7, 7, 2], #[2, 10, 1, 6, 3, 1, 5, 2, 1, 2, 3, 2, 16, 2, 1, 1, 3, 1, 1, 3, 7, 3, 2, 4, 4, 29, 2, 7, 1, 1, 4, 1, 1, 3, 3, 2, 5, 2, 1, 2, 3, 1, 4, 9, 1, 14, 3, 4, 2, 10, 1, 14, 1, 6, 6, 1, 5, 1, 7, 2, 18], #[2, 6, 6, 10, 1, 7, 2, 1, 5, 13, 6, 4, 14, 1, 2, 8, 1, 11, 7, 5, 6, 2, 6, 2, 7, 4, 1, 4, 7, 1, 2], #[2, 3, 3, 1, 1, 1, 1, 3, 14, 10, 15, 2, 3, 1, 5, 2, 1, 2, 2, 3, 8, 3, 6, 3, 1, 2, 7, 1, 4, 11, 8], #[4, 4, 4, 1, 2, 6, 1, 3, 1, 1, 1, 1, 1, 10, 1, 20, 3, 1, 2, 18, 5, 6, 1, 15, 4, 2, 2, 2, 2, 1, 4], #[4, 4, 9, 1, 2, 1, 1, 1, 1, 9, 2, 6, 5, 2, 5, 2, 6, 7, 1, 1, 1, 1, 5, 1, 2, 6, 4, 5, 4, 2, 2], #[2, 2, 5, 8, 1, 5, 1, 2, 1, 4, 5, 2, 1, 6, 1, 12, 1, 4, 1, 4, 2, 2, 1, 6, 1, 2, 1, 4, 5, 7, 4], #[2, 2, 1, 3, 1, 1, 1, 4, 6, 2, 6, 2, 2, 7, 3, 4, 11, 3, 2, 1, 5, 13, 15, 1, 6, 4, 4, 1, 14, 5, 4, 3, 1, 4, 2, 4, 1, 5, 2, 4, 1, 11, 2, 2, 9, 6, 3, 5, 7, 2, 2, 3, 2, 1, 1, 1, 4, 1, 4, 2, 2], #[1, 2, 7, 2, 1, 1, 1, 2, 5, 2, 1, 2, 4, 1, 2, 4, 1, 12, 3, 1, 1, 1, 1, 18, 9, 1, 3, 3, 1, 2, 5], #[1, 2, 1, 4, 1, 8, 1, 1, 5, 3, 2, 1, 13, 4, 1, 2, 5, 1, 8, 9, 2, 1, 1, 2, 1, 4, 1, 11, 1, 2, 2, 4, 1, 3, 1, 5, 5, 6, 3, 5, 1, 8, 8, 6, 4, 5, 4, 5, 6, 1, 5, 2, 5, 6, 7, 1, 6, 1, 5, 2, 3], #[2, 2, 10, 2, 1, 4, 3, 2, 3, 5, 1, 3, 6, 8, 1, 4, 6, 3, 6, 2, 1, 13, 3, 2, 4, 1, 1, 6, 7, 1, 1], #[3, 2, 5, 2, 4, 4, 3, 2, 7, 6, 8, 7, 4, 2, 5, 3, 3, 2, 7, 1, 1, 4, 3, 1, 1, 1, 1, 11, 2, 1, 1], #[1, 5, 3, 2, 2, 1, 2, 6, 7, 3, 13, 8, 1, 2, 2, 2, 2, 1, 1, 2, 4, 5, 9, 1, 5, 1, 6, 5, 6, 3, 1], #[1, 4, 4, 2, 4, 4, 4, 1, 1, 3, 1, 2, 5, 10, 11, 1, 1, 4, 2, 4, 3, 1, 2, 1, 1, 3, 3, 5, 4, 8, 2], #[2, 2, 5, 2, 4, 3, 2, 6, 1, 2, 6, 3, 2, 1, 4, 6, 5, 3, 1, 2, 1, 2, 5, 5, 5, 1, 8, 6, 2, 8, 1], #[4, 4, 1, 9, 11, 8, 1, 20, 2, 1, 6, 1, 1, 4, 4, 26, 1, 1, 4, 1, 6, 1, 3, 5, 8, 11, 4, 3, 3, 2, 5, 6, 4, 5, 1, 1, 3, 2, 3, 3, 10, 4, 2, 4, 5, 3, 3, 4, 1, 4, 1, 3, 1, 1, 2, 8, 10, 1, 1, 2, 1], #[3, 2, 5, 2, 4, 4, 3, 2, 7, 6, 8, 7, 4, 2, 5, 3, 3, 2, 7, 1, 1, 4, 3, 1, 1, 1, 1, 11, 2, 1, 1]]
private def tinyPicks : Array (Array ℕ) := #[#[0, 0, 1, 1, 2, 4, 2, 4, 7, 5, 6, 4, 7, 8, 10, 4, 7, 12, 7, 12, 19, 20, 10, 13, 10, 1, 19, 16, 18, 13], #[0, 0, 1, 1, 3, 4, 2, 1, 7, 8, 7, 4, 10, 9, 10, 13, 7, 16, 11, 16, 19, 16, 18, 16, 23, 13, 19, 25, 27, 25], #[0, 0, 1, 1, 3, 4, 2, 5, 7, 8, 7, 9, 11, 12, 6, 4, 11, 16, 11, 17, 19, 20, 19, 1, 23, 9, 19, 25, 26, 21], #[0, 0, 1, 1, 3, 4, 2, 5, 7, 8, 7, 4, 11, 12, 3, 13, 14, 16, 14, 17, 19, 20, 18, 21, 23, 21, 22, 17, 27, 25], #[0, 0, 1, 1, 3, 4, 2, 5, 7, 8, 7, 9, 11, 12, 10, 8, 14, 16, 14, 8, 19, 20, 6, 21, 23, 4, 22, 16, 27, 16], #[0, 0, 1, 1, 3, 4, 2, 5, 7, 8, 7, 9, 11, 12, 6, 13, 7, 16, 11, 16, 19, 20, 19, 21, 23, 9, 19, 16, 27, 25], #[0, 0, 1, 1, 3, 4, 2, 5, 7, 8, 6, 4, 11, 12, 6, 13, 14, 16, 11, 17, 19, 20, 18, 16, 23, 21, 22, 16, 27, 21], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 5, 7, 7, 10, 5, 11, 7, 10, 12, 11, 14, 14, 16, 15, 15, 17, 12, 16, 19, 25, 17], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 5, 8, 10, 2, 9, 11, 14, 13, 13, 16, 15, 17, 20, 16, 19, 22, 21, 23, 22, 26, 20], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 5, 8, 10, 2, 9, 11, 14, 13, 16, 16, 15, 18, 20, 19, 19, 22, 24, 23, 26, 26, 24], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 5, 7, 10, 10, 5, 11, 14, 14, 16, 16, 15, 17, 20, 19, 11, 17, 24, 23, 26, 18, 17], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 5, 8, 10, 10, 8, 12, 14, 14, 16, 16, 15, 17, 20, 16, 15, 22, 24, 24, 26, 25, 25], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 4, 8, 10, 1, 9, 4, 14, 14, 16, 4, 11, 18, 20, 20, 18, 2, 24, 24, 26, 26, 24], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 4, 8, 10, 10, 5, 11, 14, 10, 16, 11, 14, 14, 20, 20, 11, 22, 24, 20, 26, 26, 17], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 5, 8, 10, 10, 8, 12, 14, 14, 16, 11, 15, 17, 20, 20, 15, 10, 24, 24, 26, 26, 25], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 5, 7, 10, 10, 8, 12, 14, 14, 16, 16, 14, 18, 20, 7, 18, 14, 24, 24, 26, 26, 24], #[0, 0, 1, 2, 2, 4, 4, 6, 1, 4, 7, 10, 2, 12, 3, 11, 13, 13, 16, 15, 9, 13, 12, 22, 22, 24, 24, 22, 22, 25], #[0, 0, 1, 2, 1, 4, 4, 6, 6, 4, 8, 10, 10, 12, 3, 14, 14, 12, 7, 18, 18, 17, 20, 22, 17, 24, 24, 26, 22, 24], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 4, 8, 10, 10, 12, 12, 14, 13, 12, 16, 18, 13, 17, 20, 22, 22, 24, 24, 26, 26, 21], #[0, 0, 1, 1, 2, 1, 2, 4, 3, 5, 7, 5, 7, 8, 6, 1, 7, 9, 11, 8, 6, 16, 14, 13, 14, 17, 15, 4, 18, 17], #[0, 0, 1, 1, 3, 1, 2, 5, 7, 8, 7, 8, 7, 8, 11, 13, 14, 13, 14, 9, 7, 17, 15, 20, 19, 17, 19, 17, 22, 16], #[0, 0, 1, 1, 3, 1, 2, 4, 7, 8, 7, 5, 7, 4, 10, 13, 15, 16, 14, 17, 18, 20, 19, 21, 22, 21, 19, 4, 27, 24], #[0, 0, 1, 2, 1, 4, 4, 3, 5, 5, 3, 7, 1, 8, 8, 7, 10, 8, 8, 11, 2, 13, 8, 11, 10, 16, 16, 19, 17, 16], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 5, 7, 7, 10, 12, 4, 11, 10, 13, 4, 10, 1, 16, 16, 19, 13, 16, 15, 19, 18, 20], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 8, 4, 2, 10, 8, 8, 14, 10, 16, 11, 14, 14, 16, 20, 22, 17, 12, 16, 11, 22, 25], #[0, 0, 1, 2, 2, 4, 4, 6, 6, 8, 8, 7, 5, 12, 12, 14, 9, 16, 16, 15, 17, 17, 15, 18, 17, 9, 19, 10, 26, 21], #[0, 0, 1, 2, 1, 4, 4, 6, 6, 8, 7, 6, 1, 12, 11, 14, 14, 16, 16, 14, 18, 17, 19, 19, 14, 9, 24, 19, 22, 24], #[0, 0, 1, 2, 1, 4, 4, 6, 5, 8, 8, 7, 1, 12, 11, 14, 13, 16, 16, 15, 17, 13, 19, 22, 13, 21, 23, 14, 25, 20], #[0, 0, 1, 2, 2, 4, 4, 6, 2, 8, 8, 7, 10, 12, 12, 14, 14, 16, 7, 15, 18, 17, 20, 22, 22, 1, 23, 14, 25, 17], #[0, 0, 1, 2, 2, 4, 4, 6, 2, 8, 7, 2, 10, 12, 11, 14, 14, 16, 16, 14, 2, 17, 20, 22, 17, 9, 11, 11, 25, 25], #[0, 0, 1, 2, 2, 4, 4, 6, 5, 8, 8, 7, 5, 12, 8, 14, 10, 16, 7, 2, 17, 16, 16, 22, 5, 21, 23, 23, 25, 25]]
private def tinyRoots : Array (Array ℕ) := #[#[0, 0, 65793, 65794, 65794, 66051, 66052, 66052, 66309, 66309, 131846, 131847, 131847, 131847, 132104, 132363, 132106, 132106, 132364, 132363, 132365, 132366, 132366, 132365, 198159, 198680, 132623, 198160, 198160, 198418], #[0, 0, 65793, 65794, 65794, 66051, 66309, 132104, 66309, 131846, 131846, 132106, 131847, 132104, 132105, 132105, 132365, 132363, 132364, 132364, 132365, 132365, 132366, 132623, 198160, 198419, 198160, 198162, 198419, 198418], #[0, 0, 65793, 66309, 65794, 66051, 132364, 131846, 66309, 131846, 132106, 132104, 132104, 132104, 198939, 264998, 198162, 132363, 198680, 132365, 132365, 132366, 198160, 332365, 198160, 331320, 198939, 198418, 198419, 198943], #[0, 0, 65793, 131846, 65794, 66051, 198160, 131847, 66309, 131846, 132364, 198942, 132104, 132104, 265521, 132363, 132364, 132363, 198419, 132366, 132365, 132366, 198420, 198160, 198160, 198422, 198678, 265262, 198419, 198680], #[0, 0, 65793, 131847, 65794, 66051, 198161, 132104, 66309, 131846, 132365, 132105, 132104, 132104, 198418, 264737, 132364, 132363, 198420, 265780, 132365, 132366, 332365, 198160, 198160, 398694, 198679, 265781, 198419, 331583], #[0, 0, 65793, 132105, 65794, 66051, 198422, 132105, 66309, 131846, 198160, 132363, 132104, 132104, 265519, 132365, 265782, 132363, 265257, 198419, 132365, 132366, 198420, 198161, 198160, 398690, 265259, 331843, 198419, 198940], #[0, 0, 65793, 132105, 65794, 66051, 198678, 132106, 66309, 131846, 198679, 265258, 132104, 132104, 265521, 132365, 132365, 132363, 265259, 132623, 132365, 132366, 198682, 265260, 198160, 198939, 198939, 331845, 198419, 265523], #[0, 0, 65793, 65794, 66051, 66052, 66052, 131846, 131846, 131847, 132104, 132105, 132106, 132365, 132363, 132366, 132365, 132366, 132623, 198159, 198160, 198161, 198162, 198419, 198420, 198679, 198422, 198422, 198681, 198681], #[0, 0, 65793, 65794, 66052, 66052, 66309, 131846, 132104, 132106, 132104, 132106, 198680, 132364, 132364, 132366, 132366, 198159, 198160, 198161, 198162, 198420, 198421, 198421, 198422, 198678, 198679, 198680, 198682, 198941], #[0, 0, 65793, 65794, 66309, 66052, 131846, 131846, 131847, 132364, 132105, 132106, 264736, 132622, 132365, 132366, 132623, 198160, 198160, 198419, 198418, 198420, 198420, 198422, 198422, 198680, 198680, 198682, 198682, 198940], #[0, 0, 65793, 65794, 66309, 66052, 131846, 131846, 132106, 132365, 132363, 132106, 132363, 198939, 132366, 132366, 132622, 198160, 198160, 198419, 198419, 198420, 198420, 265258, 198940, 198680, 198680, 198682, 264998, 265260], #[0, 0, 65793, 65794, 131846, 66052, 131847, 131846, 132104, 132623, 132106, 132106, 132363, 198420, 132365, 132366, 132623, 198160, 198161, 198420, 198419, 198420, 198940, 264738, 198678, 198680, 198680, 198682, 198939, 198940], #[0, 0, 65793, 65794, 131846, 66052, 131847, 131846, 132104, 198420, 132106, 132106, 265519, 198162, 265259, 132366, 132623, 198160, 331581, 264739, 198419, 198420, 198421, 198939, 398689, 198680, 198680, 198682, 198682, 198943], #[0, 0, 65793, 65794, 132104, 66052, 132104, 131846, 132366, 198681, 132363, 132106, 132364, 265257, 198161, 132366, 199199, 198160, 264997, 198940, 264737, 198420, 198421, 331840, 198679, 198680, 264740, 198682, 198939, 331841], #[0, 0, 65793, 65794, 132104, 66052, 132105, 131846, 132106, 198420, 132363, 132106, 132364, 198682, 132366, 132366, 198160, 198160, 264998, 198680, 198422, 198420, 198421, 265261, 332365, 198680, 198681, 198682, 198939, 199199], #[0, 0, 65793, 65794, 132106, 66052, 132106, 131846, 198161, 198680, 198162, 132106, 132366, 199199, 132623, 132366, 198161, 198160, 198418, 264737, 198420, 198420, 398692, 264739, 331842, 198680, 198681, 198682, 198939, 264999], #[0, 0, 65793, 65794, 66309, 66309, 131847, 132104, 198422, 198160, 132364, 132365, 264736, 198160, 264739, 198419, 198419, 198421, 198678, 198680, 264997, 198943, 264740, 198942, 198943, 264737, 264737, 264738, 264740, 264996], #[0, 0, 65793, 65794, 132363, 66309, 132104, 132104, 132106, 198421, 132364, 132365, 132623, 198160, 265519, 198419, 198420, 198682, 265520, 198681, 198681, 198940, 198940, 198942, 264997, 264737, 264738, 264740, 264999, 264999], #[0, 0, 65793, 65794, 132104, 66309, 132106, 132104, 132363, 198939, 132365, 132365, 198160, 198160, 198418, 198419, 198679, 198943, 198679, 198681, 265258, 198943, 198941, 198942, 199199, 264737, 264738, 264740, 264997, 265781], #[0, 0, 65793, 66051, 66052, 131847, 131847, 131847, 132106, 132106, 132363, 132365, 132366, 132623, 198161, 198939, 198420, 198420, 198421, 198680, 198940, 198682, 198682, 198939, 198940, 198942, 198943, 265261, 264737, 264739], #[0, 0, 65793, 66052, 66052, 132106, 132106, 132104, 132106, 132364, 132364, 132366, 198160, 198161, 198162, 198420, 198422, 198422, 198679, 198942, 264997, 198940, 198941, 199199, 264736, 264737, 264738, 264997, 264997, 265259], #[0, 0, 65793, 132106, 66052, 198680, 198680, 198162, 132106, 132364, 198420, 264999, 264737, 331579, 198940, 198422, 198679, 198680, 264736, 198940, 198941, 198943, 264738, 264738, 264739, 265000, 265782, 466333, 265258, 265520], #[0, 0, 65793, 66051, 131846, 131847, 132104, 132106, 132363, 132364, 198161, 198160, 198682, 198419, 198420, 198679, 198679, 198682, 198940, 198940, 265260, 199199, 264997, 264740, 264999, 264998, 264999, 265257, 265258, 265260], #[0, 0, 65793, 66051, 66309, 131847, 132104, 132363, 132363, 132365, 132623, 198160, 198419, 198679, 198940, 198679, 198681, 198939, 265000, 198943, 265782, 264737, 264739, 264998, 264999, 264999, 265258, 265259, 265260, 265262], #[0, 0, 65793, 66051, 131846, 131847, 132104, 132363, 132364, 132623, 198420, 198942, 198419, 198422, 198680, 198939, 198939, 198943, 198943, 198943, 264737, 264739, 264999, 265259, 265000, 265522, 265261, 331578, 265519, 265522], #[0, 0, 65793, 66051, 131846, 131847, 132105, 132363, 132364, 132623, 198160, 198419, 198940, 198679, 198680, 198939, 264736, 198943, 199199, 264736, 264738, 264740, 264999, 264999, 265258, 331843, 265262, 332103, 265523, 265523], #[0, 0, 65793, 66051, 132364, 131847, 132106, 132363, 132365, 132623, 198162, 198681, 265782, 198679, 198680, 198939, 198940, 198943, 264736, 264739, 264740, 264997, 264999, 265001, 331320, 332369, 265519, 265781, 265523, 265780], #[0, 0, 65793, 66051, 132622, 131847, 132363, 132363, 198161, 132623, 198161, 198680, 331583, 198679, 198681, 198939, 198941, 198943, 264736, 264740, 264740, 265523, 265000, 265259, 331844, 265262, 265519, 332368, 265523, 331840], #[0, 0, 65793, 66051, 132105, 131847, 132363, 132363, 264738, 132623, 198161, 198681, 198421, 198679, 198680, 198939, 198940, 198943, 331842, 264740, 264740, 264999, 265000, 265259, 265260, 465809, 265519, 332370, 265523, 332366], #[0, 0, 65793, 66051, 132105, 131847, 132363, 132363, 264739, 132623, 198420, 265783, 198421, 198679, 198682, 198939, 198940, 198943, 264736, 264999, 399218, 265000, 265000, 265259, 265781, 398694, 398688, 398951, 265523, 265782], #[0, 0, 65793, 66051, 132106, 131847, 132364, 132363, 198419, 132623, 198162, 198939, 265262, 198679, 265001, 198939, 265258, 198943, 332106, 399218, 264997, 265260, 265521, 265259, 399745, 265519, 265520, 265523, 265524, 265782]]
private def params (i : Fin 31) : ℕ × ℕ := pairList[i.val]!
private def modulus (i : Fin 31) : ℕ := modList[i.val]!
private def pick (i : Fin 31) (r : ℕ) := (picks[i.val]!)[r]!
private def tinyPick (i : Fin 31) (n : ℕ) := (tinyPicks[i.val]!)[n]!
private def rootCode (i : Fin 31) (n : ℕ) := (tinyRoots[i.val]!)[n]!
private def mask (q : ℕ) : ℕ := if q = 31 then 2059261879 else if q = 61 then 1003596744370400749 else 2846129112537249901371071912293106725074997239

private def signature (q k m n x : ℕ) : ℕ :=
  let a : ZMod q := (k-2 : ℕ)
  let b : ZMod q := (m-2 : ℕ)
  let u : ZMod q := n
  let t : ZMod q := x
  ((a+b)*t*(t-1)-2*b*(u-1)*t+u*(b*(u-1)+2)).val

private theorem twice_polygon (k x : ℕ) :
    2 * (Nat.polygonalNumber k x : ℤ) = ((k-2 : ℕ):ℤ)*(x:ℤ)*(x-1)+2*x := by
  have hd : 2 ∣ (k-2)*x*(x-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (Nat.even_mul_pred_self x).two_dvd _
  have eqn : 2 * Nat.polygonalNumber k x = (k-2)*x*(x-1)+2*x := by
    simp only [Nat.polygonalNumber, Nat.mul_add, Nat.mul_div_cancel' hd]
  cases x with
  | zero => simp
  | succ t =>
    simp only [Nat.add_one_sub_one] at eqn
    simp only [Nat.cast_succ, add_sub_cancel_right]
    exact_mod_cast eqn

private theorem signature_split (q k m x y : ℕ) :
    signature q k m (x+y) x = (2*(Nat.polygonalNumber k x + Nat.polygonalNumber m y)) % q := by
  let a : ℤ := (k-2 : ℕ)
  let b : ℤ := (m-2 : ℕ)
  have hi : 2*((Nat.polygonalNumber k x:ℤ)+Nat.polygonalNumber m y) =
      (a+b)*x*(x-1)-2*b*(x+y-1)*x+(x+y)*(b*(x+y-1)+2) := by
    rw [mul_add, twice_polygon, twice_polygon]
    dsimp [a,b]
    ring
  have hz := congrArg (Int.castRingHom (ZMod q)) hi
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  simpa only [signature, a,b, map_mul, map_add, map_sub, map_ofNat, map_one,
    map_natCast, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] using hz.symm

private theorem allowed_mod : ∀ i : Fin 31,
    modulus i = 31 ∨ modulus i = 61 ∨ modulus i = 151 := by decide

private theorem pair_cover : sunPolygonalPairs = Finset.univ.image params := by decide

private def bracket (v e r : ℕ) : Prop := r^e < v ∧ v < (r+1)^e
private instance (v e r : ℕ) : Decidable (bracket v e r) := inferInstanceAs (Decidable (_ ∧ _))

private theorem bracket_excludes {v e r : ℕ} (h : bracket v e r) (t : ℕ) : v ≠ t^e := by
  intro he
  subst v
  by_cases ht : t ≤ r
  · exact (not_le_of_gt h.1) (Nat.pow_le_pow_left ht e)
  · exact (not_le_of_gt h.2) (Nat.pow_le_pow_left (by omega : r+1 ≤ t) e)

private def smallRow (i : Fin 31) : Prop := ∀ j : Fin 30, 1 < j.val →
    let x := tinyPick i j.val
    let v := Nat.polygonalNumber (params i).1 x + Nat.polygonalNumber (params i).2 (j.val-x)
    let r := rootCode i j.val
    0 < x ∧ x < j.val ∧ bracket v 2 (r%256) ∧ bracket v 3 (r/256%256) ∧ bracket v 5 (r/65536)

private def residueRow (i : Fin 31) : Prop := ∀ j : Fin (modulus i),
    let x := pick i j.val
    let y := j.val+modulus i-x
    0 < x ∧ x ≤ 29 ∧
    (mask (modulus i)).testBit ((2*(Nat.polygonalNumber (params i).1 x +
      Nat.polygonalNumber (params i).2 y))%modulus i) = false

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_0 : smallRow 0 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_1 : smallRow 1 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_2 : smallRow 2 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_3 : smallRow 3 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_4 : smallRow 4 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_5 : smallRow 5 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_6 : smallRow 6 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_7 : smallRow 7 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_8 : smallRow 8 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_9 : smallRow 9 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_10 : smallRow 10 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_11 : smallRow 11 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_12 : smallRow 12 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_13 : smallRow 13 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_14 : smallRow 14 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_15 : smallRow 15 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_16 : smallRow 16 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_17 : smallRow 17 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_18 : smallRow 18 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_19 : smallRow 19 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_20 : smallRow 20 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_21 : smallRow 21 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_22 : smallRow 22 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_23 : smallRow 23 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_24 : smallRow 24 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_25 : smallRow 25 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_26 : smallRow 26 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_27 : smallRow 27 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_28 : smallRow 28 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_29 : smallRow 29 := by unfold smallRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem smallRow_30 : smallRow 30 := by unfold smallRow; decide

private theorem small_table (i : Fin 31) : smallRow i := by
  fin_cases i
  · exact smallRow_0
  · exact smallRow_1
  · exact smallRow_2
  · exact smallRow_3
  · exact smallRow_4
  · exact smallRow_5
  · exact smallRow_6
  · exact smallRow_7
  · exact smallRow_8
  · exact smallRow_9
  · exact smallRow_10
  · exact smallRow_11
  · exact smallRow_12
  · exact smallRow_13
  · exact smallRow_14
  · exact smallRow_15
  · exact smallRow_16
  · exact smallRow_17
  · exact smallRow_18
  · exact smallRow_19
  · exact smallRow_20
  · exact smallRow_21
  · exact smallRow_22
  · exact smallRow_23
  · exact smallRow_24
  · exact smallRow_25
  · exact smallRow_26
  · exact smallRow_27
  · exact smallRow_28
  · exact smallRow_29
  · exact smallRow_30

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_0 : residueRow 0 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_1 : residueRow 1 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_2 : residueRow 2 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_3 : residueRow 3 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_4 : residueRow 4 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_5 : residueRow 5 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_6 : residueRow 6 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_7 : residueRow 7 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_8 : residueRow 8 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_9 : residueRow 9 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_10 : residueRow 10 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_11 : residueRow 11 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_12 : residueRow 12 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_13 : residueRow 13 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_14 : residueRow 14 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_15 : residueRow 15 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_16 : residueRow 16 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_17 : residueRow 17 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_18 : residueRow 18 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_19 : residueRow 19 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_20 : residueRow 20 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_21 : residueRow 21 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_22 : residueRow 22 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_23 : residueRow 23 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_24 : residueRow 24 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_25 : residueRow 25 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_26 : residueRow 26 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_27 : residueRow 27 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_28 : residueRow 28 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_29 : residueRow 29 := by unfold residueRow; decide

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
private theorem residueRow_30 : residueRow 30 := by unfold residueRow; decide

private theorem residue_table (i : Fin 31) : residueRow i := by
  fin_cases i
  · exact residueRow_0
  · exact residueRow_1
  · exact residueRow_2
  · exact residueRow_3
  · exact residueRow_4
  · exact residueRow_5
  · exact residueRow_6
  · exact residueRow_7
  · exact residueRow_8
  · exact residueRow_9
  · exact residueRow_10
  · exact residueRow_11
  · exact residueRow_12
  · exact residueRow_13
  · exact residueRow_14
  · exact residueRow_15
  · exact residueRow_16
  · exact residueRow_17
  · exact residueRow_18
  · exact residueRow_19
  · exact residueRow_20
  · exact residueRow_21
  · exact residueRow_22
  · exact residueRow_23
  · exact residueRow_24
  · exact residueRow_25
  · exact residueRow_26
  · exact residueRow_27
  · exact residueRow_28
  · exact residueRow_29
  · exact residueRow_30

private def powerBits (q t : ℕ) : Prop :=
  (mask q).testBit ((2*t^2)%q) = true ∧ (mask q).testBit ((2*t^3)%q) = true ∧
    (mask q).testBit ((2*t^5)%q) = true

private instance (q t : ℕ) : Decidable (powerBits q t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem power_bits (q t : ℕ) (hq : q = 31 ∨ q = 61 ∨ q = 151) : powerBits q t := by
  have hp : 0 < q := by rcases hq with h|h|h <;> omega
  have table : ∀ j : Fin q, powerBits q j.val := by
    rcases hq with rfl|rfl|rfl <;> decide
  have h := table ⟨t%q,Nat.mod_lt _ hp⟩
  have compat (e : ℕ) : (2*(t%q)^e)%q = (2*t^e)%q := ((Nat.mod_modEq t q).pow e).mul_left 2
  simpa only [powerBits,compat] using h

theorem bounded_seed {k m n : ℕ} (listed : (k,m) ∈ sunPolygonalPairs) (hn : 1 < n) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 29 ∧ x < n ∧
      let v := Nat.polygonalNumber k x + Nat.polygonalNumber m (n-x)
      ∀ t : ℕ, v ≠ t^2 ∧ v ≠ t^3 ∧ v ≠ t^5 := by
  rw [pair_cover] at listed
  obtain ⟨i,_,pairEq⟩ := Finset.mem_image.mp listed
  have hk := congrArg Prod.fst pairEq
  have hm := congrArg Prod.snd pairEq
  change (params i).1 = k at hk
  change (params i).2 = m at hm
  subst k m
  by_cases small : n < 30
  · obtain ⟨hx,hw,h2,h3,h5⟩ := small_table i ⟨n,small⟩ hn
    change tinyPick i n < n at hw
    refine ⟨tinyPick i n,hx,by omega,hw,?_⟩
    dsimp only
    exact fun t => ⟨bracket_excludes h2 t,bracket_excludes h3 t,bracket_excludes h5 t⟩
  · let q := modulus i
    have hq := allowed_mod i
    have hqpos : 0 < q := by dsimp [q]; rcases hq with h|h|h <;> omega
    let x := pick i (n%q)
    obtain ⟨hx,hb,cert⟩ := residue_table i ⟨n%q,Nat.mod_lt _ hqpos⟩
    change 0 < x at hx
    change x ≤ 29 at hb
    let y := n%q+q-x
    change (mask q).testBit ((2*(Nat.polygonalNumber (params i).1 x + Nat.polygonalNumber (params i).2 y))%q) = false at cert
    have qlarge : 29 < q := by dsimp [q]; rcases hq with h|h|h <;> omega
    have rep : x+y=n%q+q := by dsimp [y]; omega
    have total : x+(n-x) = n := by omega
    have periodic : signature q (params i).1 (params i).2 (n%q+q) x =
        signature q (params i).1 (params i).2 n x := by simp [signature,ZMod.natCast_mod]
    have calcSig := signature_split q (params i).1 (params i).2 x (n-x)
    rw [total] at calcSig
    rw [← signature_split,rep,periodic,calcSig] at cert
    refine ⟨x,hx,hb,by omega,?_⟩
    dsimp only
    intro t
    obtain ⟨t2,t3,t5⟩ := power_bits q t hq
    refine ⟨?_,?_,?_⟩ <;> intro h <;> rw [h] at cert
    · exact Bool.noConfusion (cert.symm.trans t2)
    · exact Bool.noConfusion (cert.symm.trans t3)
    · exact Bool.noConfusion (cert.symm.trans t5)

end PolygonalPowerResidues

theorem OMA.solution : OMA.R_OeisA228425_conjecture_5_R1_H2_R3.H1 := by
  intro k m hk listed n hn
  obtain ⟨x,hx,_,hxn,good⟩ := PolygonalPowerResidues.bounded_seed listed hn
  exact ⟨_,x,n-x,hx,by omega,by omega,good,rfl⟩
