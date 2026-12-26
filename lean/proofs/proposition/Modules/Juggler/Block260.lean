import Juggler.Descent

namespace Juggler.Block260

private theorem checked1 : oddBlock 11 2129921 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2131969 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2134017 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2136065 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2129921 ≤ i) (hi : i < 2138113) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2134017
  ·
    by_cases cut1_2 : i < 2131969
    ·
      exact oddBlockSound 11 2129921 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2131969 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2136065
    ·
      exact oddBlockSound 11 2134017 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2136065 checked4 i (by omega) (by omega)

end Juggler.Block260
