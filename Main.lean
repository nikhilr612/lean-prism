import LeanPrism.LspServer
import LeanPrism.Environment

def main (args : List String) : IO UInt32 := do
  LeanPrism.Environment.initEnvironment
  match args with
  | "--worker" :: _ => Lean.Server.FileWorker.workerMain {}
  | _ => Lean.Server.Watchdog.watchdogMain args
