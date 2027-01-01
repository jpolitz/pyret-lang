import { Loc, dummyLoc, isBuiltin } from '../srcloc';
import { surfaceScopeNamesInText } from './scope-names';

export type StaticCompileErrorCode =
  | 'parse-error'
  | 'well-formed'
  | 'unwelcome-test'
  | 'shadow-id'
  | 'duplicate-binding'
  | 'duplicate-column'
  | 'duplicate-field'
  | 'duplicate-sanitize'
  | 'bad-type-annotation'
  | 'bad-using-bind'
  | 'bad-load-table-src'
  | 'empty-load-table'
  | 'unsupported-newtype'
  | 'module-load-error'
  | 'cyclic-import'
  | 'provide-error'
  | 'mode-mismatch'
  | 'malformed-resource'
  | 'resource-load-error'
  | 'csv-parse-error'
  | 'csv-type-error';

export type StaticTypeErrorCode =
  | 'type-error'
  | 'apartness-violation'
  | 'missing-column'
  | 'extra-column'
  | 'table-row-width-mismatch'
  | 'row-arity-mismatch'
  | 'unordered-table-row'
  | 'dynamic-column-on-closed-row'
  | 'dynamic-column-on-closed-table'
  | 'empty-select'
  | 'order-by-columns-static'
  | 'extend-non-object'
  | 'unknown-method';

export type StaticErrorCode = StaticCompileErrorCode | StaticTypeErrorCode;

export class StaticCompileError extends Error {
  public readonly loc: Loc;
  public readonly code: StaticErrorCode;
  public readonly rawMessage: string;

  constructor(code: StaticCompileErrorCode, rawText: string, loc: Loc = dummyLoc) {
    const message = surfaceScopeNamesInText(rawText);
    const prefix = isBuiltin(loc) ? '' : `${loc.format(true)}: `;
    super(`${prefix}${message}`);
    this.name = 'StaticCompileError';
    this.loc = loc;
    this.code = code;
    this.rawMessage = message;
  }
}

export class StaticTypeError extends StaticCompileError {
  public declare readonly code: StaticTypeErrorCode;

  constructor(message: string, loc: Loc = dummyLoc, code: StaticTypeErrorCode = 'type-error') {
    super(code as unknown as StaticCompileErrorCode, message, loc);
    this.name = 'StaticTypeError';
  }
}
