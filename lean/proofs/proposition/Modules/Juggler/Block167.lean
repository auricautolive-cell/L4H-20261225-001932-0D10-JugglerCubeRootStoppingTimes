import Juggler.Descent

namespace Juggler.Block167

private theorem checked1 : oddBlock 11 1368065 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1370113 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1372161 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1374209 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1368065 ≤ i) (hi : i < 1376257) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1372161
  ·
    by_cases cut1_2 : i < 1370113
    ·
      exact oddBlockSound 11 1368065 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1370113 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1374209
    ·
      exact oddBlockSound 11 1372161 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1374209 checked4 i (by omega) (by omega)

end Juggler.Block167
