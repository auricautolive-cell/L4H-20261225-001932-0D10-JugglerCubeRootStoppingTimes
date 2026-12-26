import Juggler.Descent

namespace Juggler.Block030

private theorem checked1 : oddBlock 11 245761 = true := by decide +kernel
private theorem checked2 : oddBlock 11 247809 = true := by decide +kernel
private theorem checked3 : oddBlock 11 249857 = true := by decide +kernel
private theorem checked4 : oddBlock 11 251905 = true := by decide +kernel

theorem covered (i : Nat) (lo : 245761 ≤ i) (hi : i < 253953) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 249857
  ·
    by_cases cut1_2 : i < 247809
    ·
      exact oddBlockSound 11 245761 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 247809 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 251905
    ·
      exact oddBlockSound 11 249857 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 251905 checked4 i (by omega) (by omega)

end Juggler.Block030
