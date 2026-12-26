import Juggler.Descent

namespace Juggler.Block164

private theorem checked1 : oddBlock 11 1343489 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1345537 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1347585 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1349633 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1343489 ≤ i) (hi : i < 1351681) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1347585
  ·
    by_cases cut1_2 : i < 1345537
    ·
      exact oddBlockSound 11 1343489 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1345537 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1349633
    ·
      exact oddBlockSound 11 1347585 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1349633 checked4 i (by omega) (by omega)

end Juggler.Block164
