import Juggler.Descent

namespace Juggler.Block390

private theorem checked1 : oddBlock 11 3194881 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3196929 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3198977 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3201025 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3194881 ≤ i) (hi : i < 3203073) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3198977
  ·
    by_cases cut1_2 : i < 3196929
    ·
      exact oddBlockSound 11 3194881 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3196929 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3201025
    ·
      exact oddBlockSound 11 3198977 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3201025 checked4 i (by omega) (by omega)

end Juggler.Block390
