import { Loc, dummyLoc, isBuiltin } from '../srcloc';

export class StaticTypeError extends Error {
  public readonly loc: Loc;
  public readonly code: string;
  public readonly rawMessage: string;

  constructor(message: string, loc: Loc = dummyLoc, code: string = 'type-error') {
    const prefix = isBuiltin(loc) ? '' : `${loc.format(true)}: `;
    super(`${prefix}${message}`);
    this.name = 'StaticTypeError';
    this.loc = loc;
    this.code = code;
    this.rawMessage = message;
  }
}

export class StaticCompileError extends StaticTypeError {
  constructor(code: string, message: string, loc: Loc = dummyLoc) {
    super(message, loc, code);
    this.name = 'StaticCompileError';
  }
}
