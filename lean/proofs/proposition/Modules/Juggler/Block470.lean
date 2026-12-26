import Juggler.Descent

namespace Juggler.Block470

private theorem checked1 : oddBlock 11 3850241 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3852289 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3854337 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3856385 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3850241 ≤ i) (hi : i < 3858433) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3854337
  ·
    by_cases cut1_2 : i < 3852289
    ·
      exact oddBlockSound 11 3850241 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3852289 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3856385
    ·
      exact oddBlockSound 11 3854337 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3856385 checked4 i (by omega) (by omega)

end Juggler.Block470
