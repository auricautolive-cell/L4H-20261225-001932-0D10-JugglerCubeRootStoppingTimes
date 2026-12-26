import Juggler.Descent

namespace Juggler.Block149

private theorem checked1 : oddBlock 11 1220609 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1222657 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1224705 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1226753 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1220609 ≤ i) (hi : i < 1228801) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1224705
  ·
    by_cases cut1_2 : i < 1222657
    ·
      exact oddBlockSound 11 1220609 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1222657 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1226753
    ·
      exact oddBlockSound 11 1224705 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1226753 checked4 i (by omega) (by omega)

end Juggler.Block149
